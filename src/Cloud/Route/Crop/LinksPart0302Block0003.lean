import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0302Block0003
import Cloud.Route.Crop.Target0302
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0302Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((302,637,5,0),[(0,1179039625338073),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-3059658892542689,-2719696793371279),(9687242798473936,10540601429114728),(1359848396685639,2039772595028458),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(3633865908484586,4305441243766194)]),((302,641,3,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(2039772595028458,2719696793371278),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2283047589339795,4305441243766194)]),((302,641,9,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(2039772595028458,2719696793371278),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2244457144852783,4305441243766194)]),((302,641,10,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(2039772595028458,2719696793371278),(10763603109415485,12916323731298582),(-1359848396685640,0),(2367150330797103,4305441243766194)]),((302,643,2,0),[(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-3926417578550753,-2719696793371279),(8610882487532388,9157355030925048),(1359848396685639,2574031286159697),(9925829815789158,10763603109415485),(-5439393586742557,-2719696793371279),(1614367528186631,2152720621883097)]),((302,643,8,0),[(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,9341131439335320),(1359848396685639,2719696793371278),(9689629345988473,10763603109415485),(-2719696793371279,0),(1444142991487073,2152720621883097)]),((302,649,4,0),[(2358079250676146,3537118876014219),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2736132770283359,4305441243766194)]),((302,651,1,0),[(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-4079545190056918,-3399620991714099),(8610882487532388,9687242798473936),(0,679924198342819),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(114041230628186,2152720621883097)]),((302,651,2,0),[(2358079250676146,3537118876014219),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-4079545190056918,-3399620991714099),(8610882487532388,9687242798473936),(0,679924198342819),(9687242798473936,10763603109415485),(-1359848396685640,0),(114013128166511,2152720621883097)]),((302,662,0,0),[(2358079250676146,3537118876014219),(125567720098504814,126451999817508369),(10611356628042660,14148475504056880),(-3059658892542689,-2719696793371279),(8610882487532388,9187992478758094),(0,339962099171409),(10260114362018331,10763603109415485),(-2719696793371279,-1359848396685640),(1688556585856201,2152720621883097)]),((302,662,1,0),[(2358079250676146,3537118876014219),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,9358525421960135),(0,679924198342819),(10061580558349091,10763603109415485),(-1359848396685640,0),(1525467192118278,2152720621883097)]),((302,664,4,0),[(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,10601939735463573),(0,1359848396685639),(8880034895086618,10763603109415485),(-5439393586742557,-2719696793371279),(614852317830891,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0302.rows batchQueries = true := by native_decide
theorem linksP302L637S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L637S5O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L637S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP302L637S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L637S6O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L637S6O0.localLedger at h
  simp at h
theorem linksP302L641S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L641S3O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L641S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP302L641S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L641S9O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L641S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP302L641S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L641S10O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L641S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP302L643S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L643S2O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L643S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP302L643S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L643S8O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L643S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP302L649S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L649S4O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L649S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP302L649S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L649S5O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L649S5O0.localLedger at h
  simp at h
theorem linksP302L651S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L651S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L651S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP302L651S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L651S2O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L651S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP302L658S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L658S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L658S0O0.localLedger at h
  simp at h
theorem linksP302L658S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L658S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L658S1O0.localLedger at h
  simp at h
theorem linksP302L662S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L662S0O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L662S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP302L662S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L662S1O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L662S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP302L664S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P302L664S4O0.localLedger k = some b → Target0302.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P302L664S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0302Block0003
