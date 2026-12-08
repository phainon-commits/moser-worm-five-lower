import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0334Block0005
import Cloud.Route.Crop.Target0334
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0334Block0005
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((334,1617,1,0),[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(9687242798473936,10763603109415485),(-679924198342820,0),(10763603109415485,11839963420357033),(-2719696793371279,0),(2476775872062645,4305441243766194)]),((334,1669,1,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,12085643787229350),(-5439393586742557,-2719696793371279),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((334,1669,2,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,12085609920160152),(-5439393586742557,-2719696793371279),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,4305441243766194)]),((334,1669,5,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(0,5070615070247428),(8610882487532388,11214138172106048),(-5439393586742557,-2719696793371279),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((334,1669,6,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(0,5439393586742556),(8610882487532388,12085609920160152),(-5439393586742557,-2719696793371279),(12916323731298582,13992684042240130),(-2719696793371279,0),(4305441243766194,8610882487532388)]),((334,1669,7,0),[(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(0,5439393586742556),(8610882487532388,12085643787229350),(-5439393586742557,-2719696793371279),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]),((334,1755,0,0),[(14148475504056880,16506554754733027),(141484755040568805,142369034759572360),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(1020249062464214,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((334,1756,0,0),[(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,7074237752028440),(0,2719696793371278),(2690900777353871,3229080932824645),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,3327048996526732)]),((334,1756,1,0),[(16506554754733027,17685594380071100),(141484755040568805,148558992792597245),(0,7074237752028440),(0,2719696793371278),(2152720621883097,2690900777353871),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(0,3537568860388241)]),((334,1762,0,0),[(14148475504056880,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(2690900777353871,3229080932824645),(-5439393586742557,-2719696793371279),(1294580249301949,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]),((334,1762,1,0),[(14148475504056880,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,6799241983428195),(2690900777353871,3229080932824645),(-5439393586742557,-2719696793371279),(1294560073175619,4305441243766194),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((334,1796,1,0),[(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(1359848396685639,2719696793371278),(2152720621883097,3981339156150522),(-6799241983428197,-5439393586742557),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]),((334,1804,1,0),[(9432317002704587,18864634005409174),(155633230544625685,162707468296654125),(0,7074237752028440),(8159090380113834,10878787173485113),(2152720621883097,3776144348488416),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,4305441243766194)]),((334,1814,10,0),[(14148475504056880,16506554754733027),(159170349420639905,160938908858647015),(3537118876014220,7074237752028440),(7479166181771014,8159090380113834),(2152720621883097,4305441243766194),(-1359848396685640,-679924198342820),(6458161865649291,8561832883270771),(-2719696793371279,0),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0334.rows batchQueries = true := by native_decide
theorem linksP334L1617S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1617S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1617S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP334L1669S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1669S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1669S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP334L1669S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1669S2O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1669S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP334L1669S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1669S5O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1669S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP334L1669S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1669S6O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1669S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP334L1669S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1669S7O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1669S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP334L1755S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1755S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1755S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP334L1756S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1756S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1756S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP334L1756S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1756S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1756S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP334L1762S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1762S0O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1762S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP334L1762S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1762S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1762S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP334L1796S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1796S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1796S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP334L1804S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1804S1O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1804S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP334L1814S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1814S9O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1814S9O0.localLedger at h
  simp at h
theorem linksP334L1814S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1814S10O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1814S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP334L1814S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P334L1814S13O0.localLedger k = some b → Target0334.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P334L1814S13O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0334Block0005
