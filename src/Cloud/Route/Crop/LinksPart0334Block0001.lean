import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0334Block0001
import Cloud.Route.Crop.Target0334
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0334Block0001
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((334,525,11,0),[(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(14148475504056880,21222713256085320),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(4503304911810880,6458161865649291),(-8159090380113836,-5439393586742557),(0,2152720621883097)]),((334,545,3,0),[(9432317002704587,14148475504056880),(137947636164554584,139716195602561694),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(4305441243766194,4987205522844765),(-2719696793371279,0),(4542764370881990,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((334,545,8,0),[(9432317002704587,14148475504056880),(137947636164554584,139716195602561694),(10611356628042660,14148475504056880),(4079545190056917,5439393586742556),(4305441243766194,5381801554707742),(-2719696793371279,0),(4520686644644709,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((334,593,0,0),[(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(4305441243766194,6865904084968549),(-2719696793371279,-1359848396685640),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388)]),((334,632,0,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,6799241983428195),(3767261088295419,4305441243766194),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4195320666829612)]),((334,632,1,0),[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(5439393586742556,6799241983428195),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4073279602111335)]),((334,712,0,0),[(9432317002704587,18864634005409174),(125567720098504814,127336279536511924),(0,7074237752028440),(0,3995437944999983),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-2719696793371279,0),(134662672889960,4305441243766194)]),((334,712,1,0),[(9432317002704587,18864634005409174),(123799160660497704,125567720098504814),(0,7074237752028440),(0,3582904616253143),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]),((334,712,2,0),[(9432317002704587,18864634005409174),(125567720098504814,127336279536511924),(0,7074237752028440),(0,3995529458144411),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((334,712,3,0),[(9432317002704587,18864634005409174),(123799160660497704,125567720098504814),(0,7074237752028440),(0,3582933439290758),(9687242798473936,10225422953944710),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((334,718,0,0),[(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,7074237752028440),(0,3102488710466934),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-2719696793371279,0),(841415805004944,4305441243766194)]),((334,718,1,0),[(14148475504056880,18864634005409174),(134410517288540364,136179076726547474),(0,7074237752028440),(0,3102606884921156),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(561620490811312,4305441243766194)]),((334,718,3,0),[(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,5010525522003260),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]),((334,766,0,0),[(0,2358079250676146),(122914880941494149,123799160660497704),(3537118876014220,5305678314021330),(0,339962099171409),(7265432098855452,7534522176590839),(-3059658892542689,-2719696793371279),(8610882487532388,9149062643003162),(-1359848396685640,0),(1321461334757798,2152720621883097)]),((334,887,3,0),[(0,2358079250676146),(125567720098504814,127336279536511924),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(-2719696793371279,0),(45353770263412,2152720621883097)]),((334,1064,0,0),[(4716158501352293,9432317002704587),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,9687242798473936),(-4759469388399738,-4079545190056918),(9149062643003162,9687242798473936),(-2719696793371279,0),(150157937911876,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0334.rows batchQueries = true := by native_decide
theorem linksP334L525S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L525S11O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L525S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP334L545S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L545S3O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L545S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP334L545S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L545S8O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L545S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP334L593S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L593S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L593S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP334L632S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L632S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L632S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP334L632S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L632S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L632S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP334L712S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L712S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L712S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP334L712S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L712S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L712S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP334L712S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L712S2O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L712S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP334L712S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L712S3O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L712S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP334L718S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L718S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L718S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP334L718S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L718S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L718S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP334L718S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L718S3O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L718S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP334L766S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L766S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L766S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP334L887S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L887S3O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L887S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP334L1064S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1064S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1064S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0334Block0001
