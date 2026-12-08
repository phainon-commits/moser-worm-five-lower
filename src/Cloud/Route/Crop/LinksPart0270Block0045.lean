import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0270Block0045
import Cloud.Route.Crop.Target0270
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0270Block0045
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((270,9911,2,0),[(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12666255056949358),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((270,9911,3,0),[(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12459764653746450),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((270,9916,0,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,10898148148283178),(-4759469388399738,-4589488338814033),(11839963420357033,12613992404569589),(-2719696793371279,-1413059507146932),(3229080932824645,4281931733135380)]),((270,9916,2,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(11839963420357033,12573354083260019),(-1359848396685640,-724564328209278),(2152720621883097,3186203782068317)]),((270,9924,1,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(10763603109415485,12614210018503584),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((270,9926,0,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(11301783264886259,11570873342621646),(-5439393586742557,-5269412537156853),(11839963420357033,12604794252690648),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9926,2,0),[(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(10763603109415485,12429595580274651),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9926,3,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(10763603109415485,12614210018503584),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((270,9926,4,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(10763603109415485,12473185380636015),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((270,9926,5,0),[(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(10763603109415485,12429595580274651),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((270,9978,1,0),[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(7534522176590839,8610882487532388),(-11558711371827934,-10878787173485114),(6501921001356644,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((270,9987,1,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(7534522176590839,8610882487532388),(-11558711371827934,-11218749272656524),(6567029361025554,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((270,9987,4,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-10198862975142295),(7534522176590839,8610882487532388),(-11558711371827934,-11218749272656524),(6978623058746139,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((270,9987,6,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-10198862975142295),(7534522176590839,8610882487532388),(-11558711371827934,-11218749272656524),(6849364705409023,8610882487532388),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((270,9987,10,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(7534522176590839,8610882487532388),(-11558711371827934,-11218749272656524),(6498967360577029,8610882487532388),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]),((270,9989,4,0),[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-10878787173485114,-10198862975142295),(7534522176590839,8540873490892959),(-11218749272656524,-10878787173485114),(7534522176590839,8610882487532388),(-5439393586742557,-4079545190056918),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0270.rows batchQueries = true := by native_decide
theorem linksP270L9911S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9911S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9911S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP270L9911S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9911S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9911S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP270L9916S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9916S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9916S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP270L9916S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9916S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9916S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP270L9924S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9924S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9924S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP270L9926S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9926S0O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9926S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP270L9926S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9926S2O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9926S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP270L9926S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9926S3O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9926S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP270L9926S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9926S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9926S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP270L9926S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9926S5O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9926S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP270L9978S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9978S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9978S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP270L9987S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9987S1O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9987S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP270L9987S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9987S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9987S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP270L9987S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9987S6O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9987S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP270L9987S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9987S10O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9987S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP270L9989S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P270L9989S4O0.localLedger k = some b → Target0270.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P270L9989S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0270Block0045
