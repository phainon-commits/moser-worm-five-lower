import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0042
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0042
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,5936,3,0),[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(11558711371827932,12238635570170752),(-7331182851975211,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-3229080932824647,-2152720621883098)]),((625,5938,8,0),[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(10878787173485113,12238635570170752),(-7363824221498452,-6458161865649292),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((625,5938,10,0),[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7205621053212241,-6458161865649292),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5946,3,0),[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7254313251807431,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-4116940018914856,-2152720621883098)]),((625,5946,13,0),[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7517612420997960,-6458161865649292),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,5957,0,0),[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(0,3537118876014220),(16318180760227669,17678029156913308),(-8507875436279230,-7534522176590841),(10878787173485113,11558711371827932),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((625,6184,0,0),[(58362461454234633,58951981266903670),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-8516484157038942,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]),((625,6234,1,0),[(63668139768255964,66026219018932111),(331604894626333137,332489174345336692),(5305678314021330,7074237752028440),(10198862975142293,10878787173485113),(-5516346593575438,-5381801554707744),(2719696793371278,3399620991714097),(-7534522176590841,-6845669591986758),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,6398,9,0),[(56593902016227524,58951981266903670),(325414936593308252,328952055469322472),(0,7074237752028440),(8159090380113834,10878787173485113),(-4939894668327283,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,6408,13,0),[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-5349938407200112,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,6416,3,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5092232348458807,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,6416,20,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(8159090380113834,10878787173485113),(-5381801554707744,-4305441243766195),(5439393586742556,8159090380113834),(-6458161865649292,-4524447330477549),(0,2719696793371278),(-2152720621883098,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L5936S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5936S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5936S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L5938S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5938S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5938S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L5938S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5938S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5938S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L5946S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5946S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5946S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L5946S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5946S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5946S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L5957S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L5957S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L5957S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L6184S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6184S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6184S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L6234S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6234S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6234S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L6398S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6398S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6398S5O0.localLedger at h
  simp at h
theorem linksP625L6398S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6398S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6398S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L6408S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6408S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6408S5O0.localLedger at h
  simp at h
theorem linksP625L6408S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6408S13O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6408S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L6416S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6416S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6416S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L6416S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6416S15O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6416S15O0.localLedger at h
  simp at h
theorem linksP625L6416S20O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6416S20O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6416S20O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L6428S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L6428S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L6428S0O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0042
