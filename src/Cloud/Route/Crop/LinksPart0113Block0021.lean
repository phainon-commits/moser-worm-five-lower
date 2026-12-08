import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0021
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0021
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,1781,40,0),[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(11034783217665942,13598483966856391),(-10070499126763167,-8610882487532389),(8159090380113834,10666744732661584),(-12916323731298583,-11759395103887286),(0,2719696793371278),(-2152720621883098,-279775138067301)]),((113,1781,44,0),[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10079419136329121),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1781,46,0),[(66026219018932111,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-10330905183553073,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-11754864842950121),(2719696793371278,5439393586742556),(-2152720621883098,0)]),((113,1787,1,0),[(66026219018932111,70742377520284405),(84890853024341283,86659412462348393),(0,3537118876014220),(13598483966856391,16318180760227669),(-10763603109415486,-9687242798473938),(8159090380113834,10831802019292683),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1810,5,0),[(66026219018932111,70742377520284405),(86659412462348393,88427971900355503),(0,3537118876014220),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-11337620388705082),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((113,1837,0,0),[(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-9956332876209325,-9687242798473938),(7819128280942424,8159090380113834),(-12916323731298583,-11100629447097801),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1837,1,0),[(66026219018932111,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-9956332876209325,-9687242798473938),(7479166181771014,7819128280942424),(-12916323731298583,-10900002370321759),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1882,5,0),[(70742377520284405,71921417145622478),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9655724086265807,-8610882487532389),(6799241983428195,7479166181771014),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4208103684011940,-2152720621883098)]),((113,1893,0,0),[(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(5305678314021330,7074237752028440),(17678029156913308,17848010206499012),(-8879972565267777,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10872517442227873),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((113,1893,2,0),[(67205258644270184,68384298269608258),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10811765684694496),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]),((113,1895,1,0),[(68384298269608258,69563337894946331),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,17848010206499012),(-9149062643003164,-8610882487532389),(7819128280942424,8159090380113834),(-11839963420357035,-10836224193838789),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]),((113,1911,1,0),[(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10523412090056980,-8610882487532389),(8159090380113834,9518938776799473),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((113,1911,2,0),[(70742377520284405,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-10523412090056980,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((113,1973,0,0),[(70742377520284405,75458536021636699),(84890853024341283,86659412462348393),(0,3537118876014220),(12238635570170752,13598483966856391),(-9149062643003164,-8610882487532389),(10878787173485113,13598483966856391),(-15069044353181680,-13319446338264068),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((113,1973,2,0),[(70742377520284405,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(11268818356765788,13598483966856391),(-9921577697164981,-8610882487532389),(10878787173485113,13125831906539799),(-15069044353181680,-13857060121045704),(2719696793371278,5439393586742556),(-2152720621883098,-762010498102968)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L1781S40O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1781S40O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1781S40O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L1781S44O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1781S44O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1781S44O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L1781S46O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1781S46O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1781S46O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L1787S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1787S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1787S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L1810S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1810S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1810S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L1837S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1837S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1837S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L1837S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1837S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1837S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L1882S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1882S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1882S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L1893S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1893S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1893S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L1893S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1893S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1893S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L1895S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1895S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1895S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L1911S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1911S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1911S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L1911S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1911S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1911S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L1973S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1973S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1973S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L1973S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1973S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1973S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L1973S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L1973S3O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L1973S3O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0021
