import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0013Block0001
import Cloud.Route.Crop.Target0013
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0013Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((13,786,7,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10651441140839809),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((13,786,9,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12128070578022941),(-5439393586742557,0),(-2152720621883098,0)]),((13,786,11,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,11217805183066638),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((13,786,13,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(2892001993098682,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10611156622316965),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((13,786,15,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(2700521907309815,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,10468386028945857),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((13,799,0,0),[(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(5381801554707742,5919981710178516),(-21757574346970227,-16318180760227671),(8610882487532388,12176867260129486),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((13,799,1,0),[(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4843621399236968,5381801554707742),(-21757574346970227,-16318180760227671),(8610882487532388,11678783552861117),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((13,799,2,0),[(16506554754733027,17685594380071100),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,4843621399236968),(-21757574346970227,-16318180760227671),(8610882487532388,11180770462034904),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]),((13,799,4,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12812994582600075),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((13,799,5,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(10611356628042660,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12681647279611800),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((13,799,9,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12592308833371696),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((13,799,10,0),[(16506554754733027,18864634005409174),(99039328528398163,106113566280426603),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12724814822472101),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]),((13,799,11,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11565838318238247),(-10878787173485114,-5439393586742557),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0013.rows batchQueries = true := by native_decide
theorem linksP13L786S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S7O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP13L786S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S9O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP13L786S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S11O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP13L786S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S12O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S12O0.localLedger at h
  simp at h
theorem linksP13L786S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S13O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP13L786S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S14O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S14O0.localLedger at h
  simp at h
theorem linksP13L786S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L786S15O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L786S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP13L799S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L799S0O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L799S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP13L799S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L799S1O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L799S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP13L799S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L799S2O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L799S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP13L799S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L799S3O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L799S3O0.localLedger at h
  simp at h
theorem linksP13L799S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L799S4O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L799S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP13L799S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L799S5O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L799S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP13L799S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L799S9O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L799S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP13L799S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L799S10O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L799S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP13L799S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P13L799S11O0.localLedger k = some b → Target0013.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P13L799S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0013Block0001
