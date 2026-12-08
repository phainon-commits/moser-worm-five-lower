import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0014
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,2085,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-7576200288982378,-4305441243766195),(2719696793371278,5439393586742556),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((625,2085,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8112121438880063,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]),((625,2085,2,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-6906294528154629,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,5439393586742556),(-4305441243766195,0)]),((625,2085,3,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-7642011930769098,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,5439393586742556),(-4305441243766195,0)]),((625,2085,8,0),[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(10878787173485113,16318180760227669),(-7539284462980807,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]),((625,2093,4,0),[(56593902016227524,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(50440315826549,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]),((625,2101,4,0),[(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-4843621399236970,-4305441243766195),(477690687579695,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]),((625,2127,0,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,-34073874492714),(2719696793371278,5439393586742556),(-5919981710178518,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]),((625,2127,1,0),[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-4305441243766195,-113072055988376),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]),((625,2294,0,0),[(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(1768559438007110,3537118876014220),(12645448426670905,16318180760227669),(-11301783264886261,-10763603109415486),(8159090380113834,10878787173485113),(-15355943104995571,-12916323731298583),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,2294,1,0),[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-9611122597284150),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,2334,0,0),[(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(1768559438007110,3537118876014220),(10878787173485113,16318180760227669),(-11301783264886261,-10763603109415486),(5439393586742556,8159090380113834),(-16333877786512893,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,2334,2,0),[(66026219018932111,75458536021636699),(325414936593308252,332489174345336692),(0,3537118876014220),(10878787173485113,16318180760227669),(-12916323731298583,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8764009918894567),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,2350,0,0),[(66026219018932111,75458536021636699),(311266461089251372,318340698841279812),(1768559438007110,3537118876014220),(14274504895402169,16318180760227669),(-11116348811237176,-10763603109415486),(10878787173485113,12883002858663564),(-16073703034599848,-14323366429343347),(2719696793371278,5439393586742556),(-2152720621883098,-1086846132025947)]),((625,2350,1,0),[(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(14509793116062334,16318180760227669),(-11737011132875345,-10763603109415486),(10878787173485113,12758560114336003),(-14820942130573750,-13357639745407931),(2719696793371278,5439393586742556),(-2152720621883098,-1155490357834299)]),((625,2350,4,0),[(66026219018932111,75458536021636699),(332489174345336692,339563412097365133),(0,3537118876014220),(14281314338038753,16318180760227669),(-11634742671961075,-10763603109415486),(10878787173485113,13344520219261447),(-12916323731298583,-10548378605239240),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L2085S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2085S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2085S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L2085S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2085S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2085S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L2085S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2085S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2085S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L2085S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2085S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2085S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L2085S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2085S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2085S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L2093S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2093S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2093S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L2101S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2101S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2101S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L2127S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2127S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2127S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L2127S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2127S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2127S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L2294S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2294S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2294S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L2294S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2294S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2294S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L2334S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2334S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2334S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L2334S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2334S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2334S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L2350S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2350S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2350S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L2350S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2350S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2350S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L2350S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2350S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2350S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0014
