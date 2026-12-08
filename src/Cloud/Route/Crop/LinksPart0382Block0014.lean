import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0382Block0014
import Cloud.Route.Crop.Target0382
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0382Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((382,8065,0,0),[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(2719696793371278,5439393586742556),(12916323731298582,13454503886769356),(0,5185923793954742),(8909952487555225,12916323731298582),(0,2719696793371278),(581449299538669,4305441243766194)]),((382,8065,4,0),[(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(0,7074237752028440),(2389090427029771,5439393586742556),(12916323731298582,14374860227194732),(0,3225309438352701),(12916323731298582,14699205869478253),(0,2719696793371278),(0,4305441243766194)]),((382,8065,5,0),[(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(2389090427029771,5439393586742556),(12916323731298582,14374860227194732),(0,3225309438352701),(12916323731298582,14699205869478253),(0,2719696793371278),(0,4305441243766194)]),((382,8065,6,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(0,7074237752028440),(2925333674372806,5439393586742556),(12916323731298582,14292291591914492),(0,2778034981792355),(12916323731298582,14348721334957474),(0,2719696793371278),(0,4305441243766194)]),((382,8065,7,0),[(16506554754733027,18864634005409174),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(2925333674372806,5439393586742556),(12916323731298582,14292291591914492),(0,2778034981792355),(12916323731298582,14348721334957474),(0,2719696793371278),(0,4305441243766194)]),((382,8065,16,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(3021971554888952,5439393586742556),(12916323731298582,14370149822272473),(0,2701313099692352),(12916323731298582,14416843143209050),(0,2719696793371278),(0,4305441243766194)]),((382,8065,17,0),[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(3021971554888952,5439393586742556),(12916323731298582,14370149822272473),(0,2701313099692352),(12916323731298582,14416843143209050),(0,2719696793371278),(0,4305441243766194)]),((382,8065,18,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(0,7074237752028440),(2583586123129125,5439393586742556),(12916323731298582,14622816893462706),(0,2963596256806947),(12916323731298582,14877327197908429),(0,2719696793371278),(0,4305441243766194)]),((382,8065,19,0),[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(2583586123129125,5439393586742556),(12916323731298582,14622816893462706),(0,2963596256806947),(12916323731298582,14877327197908429),(0,2719696793371278),(0,4305441243766194)]),((382,8075,3,0),[(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(7074237752028440,8842797190035550),(10878787173485113,12238635570170752),(5381801554707742,6458161865649291),(5439393586742556,6799241983428195),(4540967975062625,6458161865649291),(0,1359848396685639),(0,1076360310941548)]),((382,8227,3,0),[(9432317002704587,11790396253380733),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(4305441243766194,6193724186472963),(8159090380113834,10878787173485113),(4516165030618829,6458161865649291),(0,1359848396685639),(0,2152720621883097)]),((382,8389,1,0),[(9432317002704587,11790396253380733),(130873398412526144,134410517288540364),(10611356628042660,12379916066049770),(13598483966856391,14958332363542030),(7534522176590839,8567955617036174),(8159090380113834,9518938776799473),(7228940331794795,8610882487532388),(0,679924198342819),(1076360310941548,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0382.rows batchQueries = true := by native_decide
theorem linksP382L8065S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8065S0O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8065S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP382L8065S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8065S4O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8065S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP382L8065S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8065S5O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8065S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP382L8065S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8065S6O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8065S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP382L8065S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8065S7O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8065S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP382L8065S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8065S16O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8065S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP382L8065S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8065S17O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8065S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP382L8065S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8065S18O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8065S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP382L8065S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8065S19O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8065S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP382L8065S23O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8065S23O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8065S23O0.localLedger at h
  simp at h
theorem linksP382L8065S24O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8065S24O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8065S24O0.localLedger at h
  simp at h
theorem linksP382L8065S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8065S25O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8065S25O0.localLedger at h
  simp at h
theorem linksP382L8065S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8065S26O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8065S26O0.localLedger at h
  simp at h
theorem linksP382L8075S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8075S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8075S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP382L8227S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8227S3O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8227S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP382L8389S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P382L8389S1O0.localLedger k = some b → Target0382.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P382L8389S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0382Block0014
