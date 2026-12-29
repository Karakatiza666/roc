# The importer: the record encoder for the library's local format is built
# here, so its evidence selects the library's local methods.
LocalFormatTable :: [].{}

import LocalFormatLib

Job := [Pending, Failed].{
	status : Job -> [Ok(Str), Err(Str)]
	status = |job| match job {
		Pending => Ok("cv")
		Failed => Err("broken")
	}
}

expect LocalFormatLib.forward_format(Job.Pending)({ count: 7 }, "n") == Ok("n7 site|1 fwd|1")
expect LocalFormatLib.with_format(Job.Pending)({ count: 7 }, "n") == Ok("n7 site|1 fwd|1")
