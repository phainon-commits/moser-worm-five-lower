import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0334Block0003
import Cloud.Route.Crop.Target0334
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0334Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((334,1145,2,0),[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(0,1359848396685639),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(10763603109415485,11839963420357033),(-2719696793371279,0),(221505764648530,2152720621883097)]),((334,1177,0,0),[(0,4716158501352293),(119377762065479929,120262041784483484),(0,3537118876014220),(0,1359848396685639),(8610882487532388,10763603109415485),(-3399620991714099,-2719696793371279),(10763603109415485,11839963420357033),(-1359848396685640,0),(2216318654380972,4305441243766194)]),((334,1177,3,0),[(0,4716158501352293),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,9721449258939682),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(1144366827042664,2152720621883097)]),((334,1178,0,0),[(0,1179039625338073),(120262041784483484,123799160660497704),(12379916066049770,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2638088325531593,4305441243766194)]),((334,1178,1,0),[(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,9750233385454073),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(1075803305739635,2152720621883097)]),((334,1198,1,0),[(0,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(856559428967955,2152720621883097)]),((334,1251,0,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(0,489642880702767),(10763603109415485,10989337213682162),(-4727881050541368,-4079545190056918),(11839963420357033,12378143575827807),(-2719696793371279,-1370254413984641),(2152720621883097,3969221230561163)]),((334,1259,1,0),[(2358079250676146,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(0,1359848396685639),(10763603109415485,11527990066969825),(-5439393586742557,-4079545190056918),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((334,1280,1,0),[(0,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(0,1359848396685639),(10763603109415485,11837744046460666),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-4914139122490306,-2719696793371279),(2152720621883097,4305441243766194)]),((334,1292,0,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(10763603109415485,11264721882544733),(-3399620991714099,-2719696793371279),(11839963420357033,12814430690449251),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]),((334,1292,1,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(1359848396685639,2458331289716758),(10763603109415485,11264735573487600),(-3987641313325079,-2719696793371279),(11839963420357033,12892946086064858),(-5077188163975568,-2719696793371279),(2152720621883097,4305441243766194)]),((334,1292,2,0),[(0,2358079250676146),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(1359848396685639,2458301025527262),(10763603109415485,11264721882544733),(-3987620416622808,-2719696793371279),(11839963420357033,12892928792242289),(-2719696793371279,-200366948861564),(2152720621883097,4305441243766194)]),((334,1295,0,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(10763603109415485,11770909907414548),(-3059658892542689,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((334,1295,1,0),[(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(10763603109415485,11827134286314522),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((334,1295,2,0),[(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(1359848396685639,2719696793371278),(10763603109415485,11770909907414548),(-4079545190056918,-2719696793371279),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0334.rows batchQueries = true := by native_decide
theorem linksP334L1145S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1145S2O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1145S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP334L1177S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1177S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1177S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP334L1177S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1177S3O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1177S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP334L1178S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1178S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1178S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP334L1178S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1178S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1178S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP334L1198S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1198S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1198S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP334L1251S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1251S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1251S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP334L1259S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1259S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1259S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP334L1280S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1280S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1280S0O0.localLedger at h
  simp at h
theorem linksP334L1280S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1280S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1280S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP334L1292S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1292S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1292S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP334L1292S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1292S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1292S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP334L1292S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1292S2O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1292S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP334L1295S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1295S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1295S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP334L1295S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1295S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1295S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP334L1295S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1295S2O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1295S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0334Block0003
