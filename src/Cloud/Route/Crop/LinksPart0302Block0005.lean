import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0302Block0005
import Cloud.Route.Crop.Target0302
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0302Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((302,893,1,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-679924198342820,0),(9687242798473936,10763603109415485),(4079545190056917,5439393586742556),(10763603109415485,11839963420357033),(-2719696793371279,0),(3013287894231441,4305441243766194)]),((302,894,0,0),[(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-1359848396685640,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,0),(2524601938377498,4305441243766194)]),((302,902,2,0),[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10622862378468426),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(3426381110483955,4305441243766194)]),((302,981,0,0),[(0,589519812669036),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(9687242798473936,10712448702832021),(4079545190056917,4759469388399736),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]),((302,981,1,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(9687242798473936,10297083510639491),(4079545190056917,5438536101373506),(11839963420357033,12916323731298582),(-2719696793371279,-255724474905262),(3698227030903323,4305441243766194)]),((302,1000,0,0),[(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(174747591877319,4305441243766194)]),((302,1000,6,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(700693088456393,4305441243766194)]),((302,1000,7,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(564405516820878,4305441243766194)]),((302,1000,8,0),[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(14148475504056880,21222713256085320),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-2719696793371279,0),(419405461490236,4305441243766194)]),((302,1004,2,0),[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(1633013871795826,4305441243766194)]),((302,1004,3,0),[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(1531758540653730,4305441243766194)]),((302,1004,4,0),[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,12916323731298582),(-2719696793371279,0),(1435824662831334,4305441243766194)]),((302,1005,3,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(1617002674400598,4305441243766194)]),((302,1005,4,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-2719696793371279,0),(1560402154859746,4305441243766194)]),((302,1006,1,0),[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(9239946724635379,10267288416080748),(1359848396685639,2719696793371278),(10763603109415485,12438854260532584),(-5439393586742557,-2719696793371279),(3382172335389806,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0302.rows batchQueries = true := by native_decide
theorem linksP302L893S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L893S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L893S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP302L894S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L894S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L894S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP302L902S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L902S2O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L902S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP302L939S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L939S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L939S0O0.localLedger at h
  simp at h
theorem linksP302L981S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L981S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L981S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP302L981S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L981S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L981S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP302L1000S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1000S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1000S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP302L1000S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1000S6O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1000S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP302L1000S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1000S7O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1000S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP302L1000S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1000S8O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1000S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP302L1004S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1004S2O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1004S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP302L1004S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1004S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1004S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP302L1004S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1004S4O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1004S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP302L1005S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1005S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1005S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP302L1005S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1005S4O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1005S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP302L1006S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L1006S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L1006S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0302Block0005
