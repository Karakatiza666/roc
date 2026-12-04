## A constant whose evaluation crashes: the compilation that evaluates it
## reports the crash in this module.
Config := [].{
	fail : I64 -> I64
	fail = |_| crash "the constant fails"

	bad : I64
	bad = Config.fail(1)
}
