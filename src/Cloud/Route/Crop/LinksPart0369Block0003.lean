import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0369Block0003
import Cloud.Route.Crop.Target0369
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0369Block0003
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((369,531,0,0),[(59541501079572706,60131020892241743),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16658142859399078),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-9149062643003164,-8610882487532389),(1359848396685639,2719696793371278),(-3956500903485648,-2152720621883098)]),((369,531,1,0),[(58951981266903670,60131020892241743),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-9394114667655468,-8610882487532389),(1359848396685639,2719696793371278),(-3887351553943091,-2152720621883098)]),((369,531,2,0),[(58951981266903670,60131020892241743),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-9096646507948094,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-167030944131797)]),((369,531,3,0),[(58951981266903670,60131020892241743),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-9099990700887394,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((369,531,4,0),[(58951981266903670,60131020892241743),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-9391327479918081,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((369,531,5,0),[(58951981266903670,60131020892241743),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-9394114667655468,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-47878668358501)]),((369,532,7,0),[(60131020892241743,61310060517579817),(205152894808824767,208690013684838987),(0,3537118876014220),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10730455895582099,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((369,532,10,0),[(60131020892241743,61310060517579817),(208690013684838987,212227132560853208),(0,3537118876014220),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10222591090499021,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,0)]),((369,536,0,0),[(60131020892241743,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16998104958570488,17338067057741898),(-6458161865649292,-5454160349488749),(8159090380113834,9518938776799473),(-9122979235113314,-8610882487532389),(1359848396685639,2719696793371278),(-3858689925338565,-2152720621883098)]),((369,536,1,0),[(58951981266903670,61310060517579817),(208690013684838987,212227132560853208),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-10560242167521646,-8610882487532389),(0,2719696793371278),(-4107368608698798,-2152720621883098)]),((369,557,7,0),[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(1768559438007110,3537118876014220),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,7479166181771014),(-9687242798473938,-9097575330335241),(1359848396685639,2719696793371278),(-2152720621883098,-1091212101648705)]),((369,627,1,0),[(62489100142917890,63668139768255964),(206921454246831877,207805733965835432),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-126784616133793)]),((369,627,2,0),[(62489100142917890,63668139768255964),(206921454246831877,207805733965835432),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6996342021120067),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-259583159065993)]),((369,651,0,0),[(61899580330248853,62489100142917890),(206921454246831877,207363594106333654),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6592706904516986,-6458161865649292),(5439393586742556,6799241983428195),(-8072702332061615,-7938157293193922),(1359848396685639,2719696793371278),(-2152720621883098,-1300268475775303)]),((369,651,1,0),[(61310060517579817,61899580330248853),(206921454246831877,207363594106333654),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6592706904516986,-6458161865649292),(5439393586742556,6742075991918132),(-8072702332061615,-7938157293193922),(1359848396685639,2719696793371278),(-2152720621883098,-1242989894274554)]),((369,651,4,0),[(61310060517579817,62489100142917890),(206921454246831877,207363594106333654),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6727251943384680,-6458161865649292),(6799241983428195,8159090380113834),(-8072702332061615,-7803612254326228),(1359848396685639,2719696793371278),(-2152720621883098,-1108449719294458)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0369.rows batchQueries = true := by native_decide
theorem linksP369L531S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L531S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L531S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP369L531S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L531S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L531S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP369L531S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L531S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L531S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP369L531S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L531S3O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L531S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP369L531S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L531S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L531S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP369L531S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L531S5O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L531S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP369L532S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L532S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L532S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP369L532S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L532S10O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L532S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP369L536S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L536S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L536S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP369L536S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L536S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L536S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP369L557S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L557S7O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L557S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP369L627S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L627S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L627S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP369L627S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L627S2O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L627S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP369L651S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L651S0O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L651S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP369L651S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L651S1O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L651S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP369L651S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P369L651S4O0.localLedger k = some b → Target0369.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P369L651S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0369Block0003
