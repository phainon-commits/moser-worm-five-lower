import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0012
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,1659,3,0),[(66026219018932111,70742377520284405),(208690013684838987,210458573122846097),(0,3537118876014220),(13598483966856391,16318180760227669),(-6458161865649292,-4352886125408587),(8159090380113834,9518938776799473),(-9950100254613014,-8610882487532389),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]),((369,1838,0,0),[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-7297867743947716,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2219993141316945,-2152720621883098)]),((369,1838,1,0),[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-7237391246423564,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2219993141316945,-2152720621883098)]),((369,1954,0,0),[(58951981266903670,61310060517579817),(208690013684838987,209574293403842542),(6189958033024885,6632097892526662),(16318180760227669,16998104958570488),(-7252279786503680,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2287265660750792,-2152720621883098)]),((369,1954,1,0),[(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(16318180760227669,17678029156913308),(-7163263437708926,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8072702332061615),(2719696793371278,3399620991714097),(-2690900777353873,-2152720621883098)]),((369,1975,0,0),[(61310060517579817,63668139768255964),(209132153544340764,209574293403842542),(6189958033024885,6632097892526662),(16318180760227669,16998104958570488),(-6992074049825200,-6458161865649292),(6799241983428195,7479166181771014),(-8610882487532389,-8341792409797002),(3399620991714097,4079545190056917),(-2219993141316945,-2152720621883098)]),((369,1991,0,0),[(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(6189958033024885,6632097892526662),(16318180760227669,16998104958570488),(-7049076650740783,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2287265660750792,-2152720621883098)]),((369,1991,1,0),[(61310060517579817,63668139768255964),(208690013684838987,209574293403842542),(6189958033024885,7074237752028440),(17678029156913308,19037877553598947),(-7182772310718755,-6458161865649292),(7479166181771014,8159090380113834),(-8610882487532389,-8072702332061615),(3399620991714097,4079545190056917),(-2690900777353873,-2152720621883098)]),((369,2273,0,0),[(56593902016227524,61310060517579817),(209574293403842542,210458573122846097),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-7283681765409469,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-6458161865649292),(4759469388399736,5099431487571146),(-3229080932824647,-2152720621883098)]),((369,2348,2,0),[(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10557507581827906,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-11292582951279497),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]),((369,2348,4,0),[(66026219018932111,75458536021636699),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10604239813865264,-8610882487532389),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2690900777353873,-2152720621883098)]),((369,2405,10,0),[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9291786398938147,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((369,2405,11,0),[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9278389451054615,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((369,2405,12,0),[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10552913189632048,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]),((369,2405,13,0),[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9278390171630555,-8610882487532389),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]),((369,2576,0,0),[(61310060517579817,66026219018932111),(205152894808824767,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-6657665564534281),(9518938776799473,10878787173485113),(-11032693187150874,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1883630544147711)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L1659S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1659S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1659S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L1838S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1838S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1838S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L1838S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1838S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1838S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L1954S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1954S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1954S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L1954S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1954S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1954S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L1975S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1975S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1975S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L1991S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1991S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1991S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L1991S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L1991S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L1991S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L2273S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2273S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2273S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L2348S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2348S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2348S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L2348S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2348S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2348S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L2405S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2405S10O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2405S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L2405S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2405S11O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2405S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L2405S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2405S12O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2405S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L2405S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2405S13O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2405S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L2576S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L2576S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L2576S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0012
