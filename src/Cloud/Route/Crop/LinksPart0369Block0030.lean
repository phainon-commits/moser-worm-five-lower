import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0030
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0030
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,4128,7,0),[(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12566100045268221,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((369,4128,8,0),[(56593902016227524,66026219018932111),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-12113904775611025,-10763603109415486),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((369,4142,4,0),[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-12916323731298583,-10763603109415486),(16318180760227669,19037877553598947),(-15882082436502607,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((369,4142,5,0),[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-10763603109415486,-8610882487532389),(16318180760227669,19037877553598947),(-16266511862422774,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((369,4142,6,0),[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-16880057055497817,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((369,4142,7,0),[(66026219018932111,75458536021636699),(208690013684838987,212227132560853208),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,19037877553598947),(-16880091643142955,-12916323731298583),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]),((369,4203,1,0),[(66026219018932111,70742377520284405),(209574293403842542,210458573122846097),(7074237752028440,8842797190035550),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(13598483966856391,16318180760227669),(-10763603109415486,-9065454216640954),(5439393586742556,5779355685913965),(-2152720621883098,-1076360310941549)]),((369,4426,0,0),[(61310060517579817,63668139768255964),(212227132560853208,213111412279856763),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(-7002678765939761,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]),((369,4614,0,0),[(70742377520284405,75458536021636699),(219301370312881648,226375608064910089),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(10878787173485113,13598483966856391),(-12891667063770685,-8610882487532389),(0,2719696793371278),(-4843621399236970,-4305441243766195)]),((369,4925,2,0),[(61310060517579817,63668139768255964),(213995691998860318,214879971717863873),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-7462878913718630,-6996342021120067),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(1359848396685639,2039772595028458),(-3151038955601868,-2152720621883098)]),((369,4925,4,0),[(61310060517579817,63668139768255964),(213995691998860318,214879971717863873),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-6996342021120067),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-3093050606799846,-2152720621883098)]),((369,4926,0,0),[(63668139768255964,64257659580925000),(213995691998860318,214879971717863873),(5305678314021330,7074237752028440),(16318180760227669,16658142859399078),(-7534522176590841,-7265432098855454),(6799241983428195,7479166181771014),(-8610882487532389,-8113215993733498),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]),((369,4929,4,0),[(63668139768255964,66026219018932111),(213995691998860318,214879971717863873),(5305678314021330,7074237752028440),(16658142859399078,16998104958570488),(-7523742360522766,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]),((369,4998,0,0),[(56593902016227524,61310060517579817),(212227132560853208,215764251436867428),(0,3537118876014220),(13598483966856391,13938446066027800),(-5381801554707744,-5112711476972357),(4079545190056917,5439393586742556),(-8482562324069647,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]),((369,5015,0,0),[(60131020892241743,61310060517579817),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(16998104958570488,17338067057741898),(-6458161865649292,-5919981710178518),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-4264058567510213,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L4128S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4128S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4128S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L4128S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4128S8O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4128S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L4142S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4142S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4142S1O0.localLedger at h
  simp at h
theorem linksP369L4142S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4142S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4142S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L4142S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4142S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4142S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L4142S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4142S6O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4142S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L4142S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4142S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4142S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L4203S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4203S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4203S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L4426S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4426S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4426S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L4614S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4614S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4614S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L4925S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4925S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4925S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L4925S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4925S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4925S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L4926S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4926S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4926S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L4929S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4929S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4929S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L4998S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L4998S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L4998S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L5015S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L5015S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L5015S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0030
