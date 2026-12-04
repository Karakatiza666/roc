BoxyRepeatedRowTailLocal :: [].{}

# The generalized local procedures below call `map_try` on receivers of
# generic type, and `many` takes them as values. Each use binds a row
# variable to a whole row that repeats a tag of a nearer link, which Boxy
# takes from the use's checked substitution (design.md "Row Union
# Normalization").

Value := [Int(I64), Float(F64), Decimal(Dec), Str(Str), Array(List(Value)), Object(List({ name : Str, value : Value })), Geometry(Value)]

Out := [Tag(U64, Out), Array(List(Out)), Float(F64)]

Error : [Unsupported(Str), BadSchema(Str)]

geometry : Value -> Try(Out, Error)
geometry = |geojson| {
	bad = Unsupported("not a geometry")
	fields = match geojson {
		Object(f) => f
		Geometry(inner) => return geometry(inner)
		_ => return Err(bad)
	}
	field = |name| match fields.find_first(|f| f.name == name) {
		Ok(f) => Ok(f.value)
		Err(_) => Err(bad)
	}
	number = |v| match v {
		Float(f) => Ok(Out.Float(f))
		Int(n) => Ok(Out.Float(n.to_f64()))
		Decimal(d) => Ok(Out.Float(d.to_f64()))
		_ => Err(bad)
	}
	point = |v| match v {
		Array([x, y]) => Ok(Out.Tag(88, Out.Array([number(x)?, number(y)?])))
		_ => Err(bad)
	}
	line = |v| match v {
		Array(points) => Ok(Out.Tag(89, Out.Array(points.map_try(point)?)))
		_ => Err(bad)
	}
	polygon = |v| match v {
		Array(rings) => Ok(Out.Tag(90, Out.Array(rings.map_try(line)?)))
		_ => Err(bad)
	}
	many = |tag, v, one| match v {
		Array(items) => Ok(Out.Tag(tag, Out.Array(items.map_try(one)?)))
		_ => Err(bad)
	}
	match field("type")? {
		Str("Point") => point(field("coordinates")?)
		Str("LineString") => line(field("coordinates")?)
		Str("Polygon") => polygon(field("coordinates")?)
		Str("MultiPoint") => many(91, field("coordinates")?, point)
		Str("MultiLineString") => many(92, field("coordinates")?, line)
		Str("MultiPolygon") => many(93, field("coordinates")?, polygon)
		Str("GeometryCollection") => many(94, field("geometries")?, geometry)
		_ => Err(bad)
	}
}

expect geometry(Value.Object([{ name: "type", value: Value.Str("Polygon") }, { name: "coordinates", value: Value.Array([]) }])).is_ok()

expect
	match geometry(Value.Object([{ name: "type", value: Value.Str("Point") }, { name: "coordinates", value: Value.Array([Value.Str("x"), Value.Int(1)]) }])) {
		Err(Unsupported(message)) => message == "not a geometry"
		_ => Bool.False
	}
