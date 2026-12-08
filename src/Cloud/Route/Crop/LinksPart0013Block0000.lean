import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0013Block0000
import Cloud.Route.Crop.Target0013
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0013Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((13,114,0,0),[(9432317002704587,11790396253380733),(106113566280426603,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,1452062121071842),(-21757574346970227,-19037877553598949),(4407708263528583,6458161865649291),(-5439393586742557,-4759469388399738),(-5381801554707744,-4305441243766195)]),((13,114,1,0),[(9432317002704587,14148475504056880),(106113566280426603,113187804032455044),(17685594380071100,21222713256085320),(-23117422743655867,-21757574346970227),(0,2152720621883097),(-19037877553598949,-16318180760227671),(4305441243766194,7306466376644262),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]),((13,260,0,0),[(0,9432317002704587),(99039328528398163,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-10878787173485114),(0,4151440474364275),(-21757574346970227,-10878787173485114),(249553462551853,8610882487532388),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195)]),((13,424,1,0),[(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(337162526535047,3652071259618270),(-21757574346970227,-16318180760227671),(8610882487532388,10577692355069811),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]),((13,424,2,0),[(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(147089004981801,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,11459958330710797),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098)]),((13,424,3,0),[(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-15175002883486631),(2937928621234695,3386665846954012),(-18885537351451634,-16318180760227671),(8610882487532388,10517354208126211),(-5439393586742557,0),(-3074311308894342,-2152720621883098)]),((13,424,4,0),[(9432317002704587,14148475504056880),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(349073646829516,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]),((13,479,0,0),[(1179039625338073,2358079250676146),(99039328528398163,106113566280426603),(8842797190035550,10611356628042660),(-16318180760227671,-13598483966856393),(4305441243766194,5381801554707742),(-13598483966856393,-10878787173485114),(8610882487532388,11686235749236519),(-10878787173485114,-5439393586742557),(-1614540466412324,-1076360310941549)]),((13,786,0,0),[(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,10684584031217554),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((13,786,1,0),[(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3229080932824645,3767261088295419),(-21757574346970227,-16318180760227671),(8610882487532388,10168598335286402),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((13,786,2,0),[(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(3767261088295419,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,9898047289831896),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]),((13,786,4,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2246288848893227,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10834494811581880),(-10878787173485114,-5439393586742557),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0013.rows batchQueries = true := by native_decide
theorem linksP13L114S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L114S0O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L114S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP13L114S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L114S1O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L114S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP13L260S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L260S0O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L260S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP13L260S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L260S2O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L260S2O0.localLedger at h
  simp at h
theorem linksP13L424S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L424S1O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L424S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP13L424S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L424S2O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L424S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP13L424S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L424S3O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L424S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP13L424S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L424S4O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L424S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP13L479S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L479S0O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L479S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP13L786S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S0O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP13L786S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S1O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP13L786S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S2O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP13L786S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S3O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S3O0.localLedger at h
  simp at h
theorem linksP13L786S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S4O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP13L786S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S5O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S5O0.localLedger at h
  simp at h
theorem linksP13L786S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S6O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S6O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0013Block0000
