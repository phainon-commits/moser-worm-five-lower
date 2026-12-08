import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0302Block0004
import Cloud.Route.Crop.Target0302
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0302Block0004
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((302,664,7,0),[(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(263828071930767,2152720621883097)]),((302,664,14,0),[(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,10763603109415485),(-2719696793371279,0),(390205562658246,2152720621883097)]),((302,664,19,0),[(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(214382871477881,2152720621883097)]),((302,705,0,0),[(2358079250676146,2947599063345182),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(10494513031680097,10763603109415485),(1359848396685639,2719696793371278),(11839963420357033,12109053498092420),(-1359848396685640,0),(2821025983547263,4305441243766194)]),((302,705,7,0),[(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2784634016254348,4305441243766194)]),((302,705,8,0),[(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-1359848396685640,0),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-2719696793371279,-1359848396685640),(2321008971030856,4305441243766194)]),((302,706,0,0),[(2358079250676146,2947599063345182),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-1359848396685640,0),(10494513031680097,10763603109415485),(1359848396685639,2719696793371278),(11839963420357033,12109053498092420),(-1359848396685640,0),(2276544391477872,4305441243766194)]),((302,734,2,0),[(1179039625338073,1768559438007109),(122914880941494149,123799160660497704),(5305678314021330,7074237752028440),(-679924198342820,0),(8610882487532388,9664563391326440),(2719696793371278,3399620991714097),(10359967992812403,10494513031680097),(-1359848396685640,0),(2152720621883097,3229080932824645)]),((302,758,0,0),[(0,2358079250676146),(122914880941494149,123799160660497704),(5305678314021330,7074237752028440),(-679924198342820,0),(9687242798473936,9956332876209323),(2719696793371278,3799421113090488),(10629058070547791,10763603109415485),(-1359848396685640,0),(2429189036959997,3229080932824645)]),((302,794,0,0),[(0,589519812669036),(121146321503487039,122030601222490594),(8842797190035550,10611356628042660),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(2202595285596448,3229080932824645)]),((302,797,0,0),[(294759906334518,589519812669036),(121588461362988816,122030601222490594),(8842797190035550,10611356628042660),(-679924198342820,0),(9552697759606242,9687242798473936),(2719696793371278,3399620991714097),(11301783264886259,11570873342621646),(-1359848396685640,-679924198342820),(2403291537662766,3229080932824645)]),((302,797,1,0),[(0,294759906334518),(121588461362988816,122030601222490594),(8842797190035550,10611356628042660),(-679924198342820,0),(9552697759606242,9687242798473936),(2719696793371278,3399620991714097),(11301783264886259,11570873342621646),(-1359848396685640,-679924198342820),(2495209645769428,3229080932824645)]),((302,818,1,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,0),(442234027857392,2152720621883097)]),((302,822,0,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-679924198342820,0),(9149062643003162,9687242798473936),(4079545190056917,4759469388399736),(10763603109415485,11301783264886259),(-2719696793371279,0),(2611206519499803,4305441243766194)]),((302,892,2,0),[(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(2962717874735623,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0302.rows batchQueries = true := by native_decide
theorem linksP302L664S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L664S7O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L664S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP302L664S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L664S14O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L664S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP302L664S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L664S19O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L664S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP302L664S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L664S20O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L664S20O0.localLedger at h
  simp at h
theorem linksP302L705S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L705S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L705S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP302L705S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L705S7O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L705S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP302L705S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L705S8O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L705S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP302L706S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L706S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L706S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP302L734S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L734S2O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L734S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP302L758S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L758S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L758S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP302L794S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L794S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L794S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP302L797S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L797S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L797S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP302L797S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L797S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L797S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP302L818S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L818S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L818S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP302L822S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L822S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L822S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP302L892S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L892S2O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L892S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0302Block0004
