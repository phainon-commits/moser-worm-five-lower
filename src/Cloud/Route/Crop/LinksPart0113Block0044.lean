import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0113Block0044
import Cloud.Route.Crop.Target0113
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0113Block0044
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((113,5723,6,0),[(61310060517579817,66026219018932111),(99039328528398163,106113566280426603),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7881916160903333,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6599884021027147),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((113,5723,7,0),[(61310060517579817,66026219018932111),(106113566280426603,113187804032455044),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6211072052237594),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((113,5729,0,0),[(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11265243579525567,-10763603109415486),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]),((113,5729,2,0),[(63668139768255964,66026219018932111),(84890853024341283,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-12129507406448058,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((113,5736,0,0),[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-7534522176590841,-6996342021120067),(8159090380113834,10878787173485113),(-11319617519410647,-10763603109415486),(5439393586742556,6119317785085375),(-3229080932824647,-2152720621883098)]),((113,5741,0,0),[(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12625211051385354,-10763603109415486),(5439393586742556,6119317785085375),(-2152720621883098,-1614540466412324)]),((113,5743,0,0),[(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12461981865914998,-10763603109415486),(5439393586742556,6119317785085375),(-2152720621883098,-1076360310941549)]),((113,5752,1,0),[(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12613258858262283,-10763603109415486),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]),((113,5763,1,0),[(64847179393594037,66026219018932111),(84890853024341283,88427971900355503),(7074237752028440,8842797190035550),(19037877553598947,19717801751941766),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12520134506031427,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((113,5766,5,0),[(61310060517579817,66026219018932111),(106113566280426603,113187804032455044),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4314976625185233),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((113,5766,6,0),[(61310060517579817,66026219018932111),(99039328528398163,106113566280426603),(7074237752028440,10611356628042660),(16318180760227669,21757574346970226),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-4831190743689485),(5439393586742556,6799241983428195),(-2152720621883098,0)]),((113,5799,0,0),[(66026219018932111,68384298269608258),(87543692181351948,88427971900355503),(5305678314021330,7074237752028440),(19037877553598947,19377839652770356),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-12811943262303062,-11839963420357035),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]),((113,5799,1,0),[(66026219018932111,68384298269608258),(87543692181351948,88427971900355503),(3537118876014220,5305678314021330),(19037877553598947,19377839652770356),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-12567500124320378,-11839963420357035),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]),((113,5821,0,0),[(66026219018932111,70742377520284405),(99039328528398163,102576447404412383),(0,7074237752028440),(19037877553598947,21757574346970226),(-6996342021120067,-6458161865649292),(5439393586742556,10878787173485113),(-12871337454764764,-8610882487532389),(5439393586742556,6799241983428195),(-4305441243766195,0)]),((113,5840,0,0),[(69563337894946331,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8011402216237609,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(6799241983428195,7479166181771014),(-1076360310941549,0)]),((113,5926,0,0),[(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-11564431033426686,-8610882487532389),(5439393586742556,6799241983428195),(-2690900777353873,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0113.rows batchQueries = true := by native_decide
theorem linksP113L5723S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5723S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5723S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP113L5723S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5723S7O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5723S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP113L5729S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5729S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5729S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP113L5729S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5729S2O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5729S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP113L5736S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5736S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5736S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP113L5741S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5741S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5741S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP113L5743S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5743S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5743S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP113L5752S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5752S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5752S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP113L5763S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5763S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5763S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP113L5766S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5766S5O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5766S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP113L5766S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5766S6O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5766S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP113L5799S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5799S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5799S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP113L5799S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5799S1O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5799S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP113L5821S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5821S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5821S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP113L5840S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5840S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5840S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP113L5926S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P113L5926S0O0.localLedger k = some b → Target0113.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P113L5926S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0113Block0044
