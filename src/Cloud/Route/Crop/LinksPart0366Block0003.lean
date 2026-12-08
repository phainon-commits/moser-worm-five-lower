import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0366Block0003
import Cloud.Route.Crop.Target0366
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0366Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((366,2758,4,0),[(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(0,5439393586742556),(8610882487532388,11341938079739836),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742)]),((366,2758,5,0),[(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(3537118876014220,7074237752028440),(0,5439393586742556),(8610882487532388,12703835974543899),(0,5439393586742556),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,5381801554707742)]),((366,2971,1,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,7074237752028440),(13598483966856391,16318180760227669),(6458161865649291,8423768371366280),(5439393586742556,8159090380113834),(6458161865649291,7534522176590839),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((366,3014,0,0),[(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(8610882487532388,9149062643003162),(4759469388399736,5439393586742556),(8341792409797000,8610882487532388),(-1359848396685640,0),(82151421810760,2152720621883097)]),((366,3014,1,0),[(7074237752028440,9432317002704587),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8610882487532388,9452644889564655),(4759469388399736,5439393586742556),(8072702332061613,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((366,4976,2,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(10878787173485113,12269825159318115),(8610882487532388,9390387128315886),(3830596110575056,5439393586742556),(11043010753753193,11705919722199860),(-2719696793371279,0),(1439795756838764,2152720621883097)]),((366,5254,4,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(10878787173485113,12161737327109342),(12916323731298582,13588315559473730),(3366644644450573,5439393586742556),(12916323731298582,14376379921852992),(-1359848396685640,0),(0,4305441243766194)]),((366,5254,5,0),[(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(10878787173485113,13529288140165680),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,4305441243766194)]),((366,5510,0,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,11045405227603074),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-4419507289228328,-4079545190056918),(4305441243766194,5381801554707742)]),((366,5510,1,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,11045433330064749),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((366,5604,0,0),[(0,9432317002704587),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,11041657512137162),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(-4419507289228328,-4079545190056918),(4305441243766194,5381801554707742)]),((366,5604,1,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,11045433330064749),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]),((366,5604,2,0),[(0,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(8610882487532388,10547570119034136),(10878787173485113,14651755943804278),(12916323731298582,15181751077168284),(-5439393586742557,-4079545190056918),(4305441243766194,6425893033887227)]),((366,5706,0,0),[(4716158501352293,5895198126690366),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,12645196945667714),(2719696793371278,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,5381801554707742)]),((366,5706,1,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(8610882487532388,12835128513760705),(0,5439393586742556),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0366.rows batchQueries = true := by native_decide
theorem linksP366L2758S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2758S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2758S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP366L2758S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2758S5O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2758S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP366L2971S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L2971S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L2971S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP366L3014S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L3014S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L3014S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP366L3014S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L3014S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L3014S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP366L3525S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L3525S3O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L3525S3O0.localLedger at h
  simp at h
theorem linksP366L4976S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L4976S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L4976S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP366L5254S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5254S4O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5254S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP366L5254S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5254S5O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5254S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP366L5510S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5510S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5510S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP366L5510S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5510S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5510S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP366L5604S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5604S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5604S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP366L5604S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5604S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5604S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP366L5604S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5604S2O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5604S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP366L5706S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5706S0O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5706S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP366L5706S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P366L5706S1O0.localLedger k = some b → Target0366.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P366L5706S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0366Block0003
