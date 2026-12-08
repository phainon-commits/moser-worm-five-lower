import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0016
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0016
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,2507,0,0),[(66026219018932111,70742377520284405),(311266461089251372,313035020527258482),(0,3537118876014220),(12238635570170752,13598483966856391),(-9768172123489815,-8610882487532389),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2564611196891118)]),((625,2507,4,0),[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(10878787173485113,13598483966856391),(-10512942842219209,-8610882487532389),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2510,0,0),[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8879972565267777,-8610882487532389),(8839014578456653,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4225068203376290,-2152720621883098)]),((625,2510,1,0),[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-9466963454075932,-8610882487532389),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]),((625,2510,2,0),[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-10100744581284646,-8610882487532389),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,2510,4,0),[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-9749840671566566,-8610882487532389),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2510,6,0),[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-9869598951705722,-8610882487532389),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2515,0,0),[(66026219018932111,70742377520284405),(311266461089251372,313035020527258482),(0,3537118876014220),(16318180760227669,17678029156913308),(-10313670448211081,-8610882487532389),(8839014578456653,9518938776799473),(-13723593964504745,-13454503886769358),(0,2719696793371278),(-4305441243766195,-2152720621883098)]),((625,2515,3,0),[(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,18947075977911905),(-10557799415083760,-8610882487532389),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2517,1,0),[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10005148653578289,-8610882487532389),(8839014578456653,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2517,2,0),[(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10258370568242614,-8610882487532389),(8839014578456653,9518938776799473),(-13454503886769358,-12916323731298583),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]),((625,2518,2,0),[(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10447978597738375,-8610882487532389),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2537,1,0),[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9370384660786897,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2537,3,0),[(70742377520284405,75458536021636699),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9356988433479306,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2539,1,0),[(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4288857188498366,-2152720621883098)]),((625,2551,3,0),[(66026219018932111,68384298269608258),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-8879972565267777,-8610882487532389),(10198862975142293,10878787173485113),(-12916323731298583,-12084622731121831),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L2507S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2507S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2507S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L2507S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2507S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2507S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L2510S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2510S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2510S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L2510S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2510S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2510S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L2510S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2510S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2510S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L2510S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2510S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2510S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L2510S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2510S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2510S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L2515S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2515S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2515S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L2515S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2515S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2515S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L2517S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2517S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2517S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L2517S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2517S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2517S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L2518S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2518S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2518S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L2537S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2537S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2537S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L2537S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2537S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2537S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L2539S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2539S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2539S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L2551S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2551S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2551S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0016
