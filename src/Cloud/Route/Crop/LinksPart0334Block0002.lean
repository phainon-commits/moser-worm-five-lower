import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0334Block0002
import Cloud.Route.Crop.Target0334
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0334Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((334,1096,2,0),[(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(0,679924198342819),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(9687242798473936,10763603109415485),(-1359848396685640,0),(2283603873965768,4305441243766194)]),((334,1096,7,0),[(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(0,679924198342819),(8610882487532388,9671949294715328),(-4759469388399738,-4079545190056918),(9687242798473936,10763603109415485),(-5439393586742557,-4079545190056918),(1143099333963537,2152720621883097)]),((334,1096,8,0),[(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(0,679924198342819),(8610882487532388,9671938486076222),(-4759469388399738,-4079545190056918),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(1123347626861800,2152720621883097)]),((334,1096,15,0),[(0,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(0,679924198342819),(8610882487532388,9671938486076222),(-4759469388399738,-4079545190056918),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(1104067897001012,2152720621883097)]),((334,1112,4,0),[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(15892302365065,2152720621883097)]),((334,1123,0,0),[(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(0,2531410660438143),(9687242798473936,10225422953944710),(-4079545190056918,-2719696793371279),(10494513031680097,10763603109415485),(-2719696793371279,0),(2722908760625518,4305441243766194)]),((334,1126,2,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,9248347198948322),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(4305441243766194,8451247534852644)]),((334,1126,11,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10603014834766619),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((334,1126,13,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(288533018046671,4305441243766194)]),((334,1126,14,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(1031658661904179,4305441243766194)]),((334,1126,15,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(253194532778590,4305441243766194)]),((334,1126,16,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(945010846225451,4305441243766194)]),((334,1126,17,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(0,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(93533639364991,4305441243766194)]),((334,1126,18,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(812649692889062,4305441243766194)]),((334,1126,20,0),[(0,9432317002704587),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(2719696793371278,5439393586742556),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-2719696793371279,0),(669541869977857,4305441243766194)]),((334,1135,1,0),[(0,4716158501352293),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,10626410494398854),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(413914672824546,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0334.rows batchQueries = true := by native_decide
theorem linksP334L1096S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1096S2O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1096S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP334L1096S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1096S7O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1096S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP334L1096S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1096S8O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1096S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP334L1096S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1096S15O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1096S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP334L1112S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1112S4O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1112S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP334L1123S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1123S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1123S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP334L1126S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1126S2O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1126S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP334L1126S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1126S11O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1126S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP334L1126S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1126S13O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1126S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP334L1126S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1126S14O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1126S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP334L1126S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1126S15O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1126S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP334L1126S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1126S16O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1126S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP334L1126S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1126S17O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1126S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP334L1126S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1126S18O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1126S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP334L1126S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1126S20O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1126S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP334L1135S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1135S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1135S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0334Block0002
