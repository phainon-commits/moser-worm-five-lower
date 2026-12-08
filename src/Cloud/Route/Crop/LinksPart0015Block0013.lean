import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0015Block0013
import Cloud.Route.Crop.Target0015
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0015Block0013
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((15,4534,6,0),[(9432317002704587,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(12916323731298582,14342408369143811),(-10878787173485114,-5439393586742557),(12916323731298582,17137887053300868),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]),((15,4543,0,0),[(16506554754733027,17096074567402063),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(12916323731298582,13992684042240130),(-13598483966856393,-10878787173485114),(15091706466506607,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((15,4543,3,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(12916323731298582,15030892739442359),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((15,4543,4,0),[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(12916323731298582,14800195308098350),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((15,4980,2,0),[(16506554754733027,18864634005409174),(91965090776369723,99039328528398163),(14148475504056880,21222713256085320),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8667973719288638,12916323731298582),(-10878787173485114,-5439393586742557),(0,2152720621883097)]),((15,6148,0,0),[(0,4716158501352293),(91965090776369723,99039328528398163),(0,3537118876014220),(-21757574346970227,-19037877553598949),(3229080932824645,4305441243766194),(-19037877553598949,-16318180760227671),(8617712826871243,10792479469650245),(-2719696793371279,0),(4305441243766194,5381801554707742)]),((15,6148,2,0),[(0,4716158501352293),(91965090776369723,99039328528398163),(0,3537118876014220),(-21757574346970227,-19037877553598949),(217372541054515,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,11291383912914706),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((15,6148,3,0),[(0,4716158501352293),(99039328528398163,106113566280426603),(0,3537118876014220),(-21757574346970227,-19037877553598949),(576101905485114,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,11641057078926619),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((15,6148,4,0),[(0,4716158501352293),(106113566280426603,113187804032455044),(0,3537118876014220),(-21757574346970227,-19037877553598949),(1891800794447700,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,12034727170706210),(-2719696793371279,0),(4305441243766194,6458161865649291)]),((15,6148,5,0),[(0,4716158501352293),(99039328528398163,106113566280426603),(0,3537118876014220),(-21757574346970227,-19037877553598949),(505923573499695,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12002451133184741),(-2719696793371279,0),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0015.rows batchQueries = true := by native_decide
theorem linksP15L4534S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4534S6O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4534S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP15L4543S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4543S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4543S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP15L4543S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4543S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4543S1O0.localLedger at h
  simp at h
theorem linksP15L4543S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4543S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4543S2O0.localLedger at h
  simp at h
theorem linksP15L4543S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4543S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4543S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP15L4543S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4543S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4543S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP15L4543S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4543S5O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4543S5O0.localLedger at h
  simp at h
theorem linksP15L4543S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4543S6O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4543S6O0.localLedger at h
  simp at h
theorem linksP15L4980S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4980S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4980S0O0.localLedger at h
  simp at h
theorem linksP15L4980S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L4980S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L4980S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP15L6148S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6148S0O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6148S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP15L6148S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6148S1O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6148S1O0.localLedger at h
  simp at h
theorem linksP15L6148S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6148S2O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6148S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP15L6148S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6148S3O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6148S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP15L6148S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6148S4O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6148S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP15L6148S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P15L6148S5O0.localLedger k = some b → Target0015.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P15L6148S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0015Block0013
