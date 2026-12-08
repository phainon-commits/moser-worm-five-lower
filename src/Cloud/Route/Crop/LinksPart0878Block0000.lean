import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0878Block0000
import Cloud.Route.Crop.Target0878
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0878Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((878,224,0,0),[(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(2520685608141537,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((878,224,1,0),[(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(0,8610882487532388),(0,5439393586742556),(3046595075923,8610882487532388),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((878,224,2,0),[(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(170991950076062,8610882487532388),(0,5439393586742556),(8610882487532388,16554844560358020),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((878,224,3,0),[(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(1150253932475562,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,16626889184029021),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((878,224,4,0),[(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(510213162072773,8610882487532388),(0,5439393586742556),(8610882487532388,14555448087068826),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((878,224,5,0),[(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(510213162072773,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,14627492710739827),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((878,345,0,0),[(0,4716158501352293),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,11816614598160925),(0,5439393586742556),(8610882487532388,16020948228852800),(-6119317785085377,-5439393586742557),(6458161865649291,7534522176590839)]),((878,345,1,0),[(0,4716158501352293),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,10791409414378782),(5439393586742556,10597133493941244),(8610882487532388,13068383269117120),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388)]),((878,345,2,0),[(0,4716158501352293),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,12523138587126868),(0,5439393586742556),(8610882487532388,16658799889548717),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388)]),((878,345,3,0),[(0,4716158501352293),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,12523138587126868),(0,5439393586742556),(8610882487532388,16679226055730649),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388)]),((878,413,0,0),[(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,15917034942063990),(8159090380113834,8839014578456653),(4305441243766194,8610882487532388),(0,5439393586742556),(5883808797971477,8610882487532388),(-6119317785085377,-5439393586742557),(0,2152720621883097)]),((878,413,1,0),[(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(1951013401772427,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((878,413,2,0),[(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(1617376653313655,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((878,413,3,0),[(4716158501352293,9432317002704587),(382008838609535774,396157314113592655),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(5730277123506744,8610882487532388),(5439393586742556,10723693290381639),(10661679083800717,12916323731298582),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((878,413,4,0),[(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,17685594380071100),(8159090380113834,9518938776799473),(8610882487532388,12378643655530432),(0,5439393586742556),(9762405354238959,14196973085945180),(-6799241983428197,-5439393586742557),(0,2152720621883097)]),((878,418,0,0),[(4716158501352293,9432317002704587),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(0,5439393586742556),(2757760857133843,8610882487532388),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0878.rows batchQueries = true := by native_decide
theorem linksP878L224S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L224S0O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L224S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP878L224S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L224S1O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L224S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP878L224S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L224S2O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L224S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP878L224S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L224S3O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L224S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP878L224S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L224S4O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L224S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP878L224S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L224S5O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L224S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP878L345S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L345S0O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L345S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP878L345S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L345S1O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L345S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP878L345S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L345S2O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L345S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP878L345S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L345S3O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L345S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP878L413S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L413S0O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L413S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP878L413S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L413S1O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L413S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP878L413S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L413S2O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L413S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP878L413S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L413S3O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L413S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP878L413S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L413S4O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L413S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP878L418S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P878L418S0O0.localLedger k = some b → Target0878.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P878L418S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0878Block0000
