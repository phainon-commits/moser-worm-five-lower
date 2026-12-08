import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0527Block0031
import Cloud.Route.Crop.Target0527
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0527Block0031
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((527,2499,0,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12918559768513574),(15069044353181679,15607224508652453),(-4079545190056918,-2719696793371279),(3348035770790278,4305441243766194)]),((527,2499,3,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(15069044353181679,16503368776905145),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((527,2499,7,0),[(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(15069044353181679,15750873484094885),(-5439393586742557,-2740388491787239),(4305441243766194,5832784815633221)]),((527,2503,0,0),[(4716158501352293,7074237752028440),(313035020527258482,313477160386760259),(0,3537118876014220),(-18697915454427540,-18357953355256130),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(11826134126909274,12916323731298582),(-4079545190056918,-2719696793371279),(2583542167996762,4305441243766194)]),((527,2503,1,0),[(4716158501352293,7074237752028440),(313035020527258482,313477160386760259),(0,3537118876014220),(-19037877553598949,-18697915454427540),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(11675980512453040,12916323731298582),(-4079545190056918,-2719696793371279),(2340409037073687,4305441243766194)]),((527,2503,2,0),[(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(10985896463566850,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,2503,3,0),[(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(11051677841164075,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((527,2503,4,0),[(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(10985899345870612,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]),((527,2521,9,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10084415609899712),(-13598483966856393,-12238635570170754),(10865973171537348,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((527,2521,10,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,9833901619619332),(-13598483966856393,-12238635570170754),(10914998996792933,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((527,2521,12,0),[(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,10099963476965275),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0527.rows batchQueries = true := by native_decide
theorem linksP527L2493S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2493S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2493S7O0.localLedger at h
  simp at h
theorem linksP527L2493S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2493S8O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2493S8O0.localLedger at h
  simp at h
theorem linksP527L2499S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2499S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2499S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP527L2499S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2499S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2499S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP527L2499S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2499S6O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2499S6O0.localLedger at h
  simp at h
theorem linksP527L2499S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2499S7O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2499S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP527L2503S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2503S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2503S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP527L2503S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2503S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2503S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP527L2503S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2503S2O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2503S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP527L2503S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2503S3O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2503S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP527L2503S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2503S4O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2503S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP527L2521S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2521S9O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2521S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP527L2521S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2521S10O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2521S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP527L2521S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2521S12O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2521S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP527L2525S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2525S0O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2525S0O0.localLedger at h
  simp at h
theorem linksP527L2525S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P527L2525S1O0.localLedger k = some b → Target0527.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P527L2525S1O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0527Block0031
