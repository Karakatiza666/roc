# The importer: the record encoder for the library's local format is built
# here, so its evidence selects the library's local methods.
LocalFormatBound :: [].{}

import LocalFormatBoundLib

Job := [Pending, Failed].{
	status : Job -> [Ok(Str), Err(Str)]
	status = |job| match job {
		Pending => Ok("cv")
		Failed => Err("broken")
	}
}

expect LocalFormatBoundLib.forward_format(Job.Pending)({ count: 7 }, "n") == Ok("n7 m:0 [Int(7)]")
expect LocalFormatBoundLib.with_format(Job.Pending)({ count: 7 }, "n") == Ok("n7 m:0 [Int(7)]")
