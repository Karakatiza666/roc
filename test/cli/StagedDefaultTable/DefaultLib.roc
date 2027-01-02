## Dependency module for DefaultForeign.roc: a default with an instance site,
## which the importer omits.
import DefaultQ

DefaultLib(ctx) := {
	pick : (DefaultQ(ctx) -> DefaultQ(ctx)) ?? |q| q.filter(|_r| Bool.True),
}.{}
