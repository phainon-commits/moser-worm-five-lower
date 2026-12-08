import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0015
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0015
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,2366,0,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,13598483966856391),(-10763603109415486,-10225422953944712),(2719696793371278,5439393586742556),(-16059273501393753,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2366,4,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-17115087309971327,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2366,5,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(0,3537118876014220),(11181443479963218,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-17200678040745518,-12916323731298583),(0,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2398,1,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10527831382299326,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2398,5,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-15944068540621854,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2398,6,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-10763603109415486,-8610882487532389),(5439393586742556,8159090380113834),(-15975257949625231,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2398,7,0),[(56593902016227524,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10527831382299326,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]),((625,2450,2,0),[(57772941641565597,58951981266903670),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-12916323731298583,-10743687831575282),(0,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,2458,0,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(8159090380113834,10878787173485113),(-14680658244772891,-12916323731298583),(0,2719696793371278),(-2152720621883098,-1614540466412324)]),((625,2458,1,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-15675826220480323,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,2458,2,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9670599655978997,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10373125169051775),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,2458,3,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9828084410052650,-8610882487532389),(5439393586742556,8159090380113834),(-12916323731298583,-10060169670657829),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,2458,4,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9606807067977220,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10448344650316087),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,2458,5,0),[(61310060517579817,63668139768255964),(311266461089251372,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9764327850847892,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10138883224657040),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]),((625,2458,6,0),[(61310060517579817,63668139768255964),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10400825549351836,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-9450339046555441),(0,2719696793371278),(-2152720621883098,-1076360310941549)]),((625,2458,7,0),[(61310060517579817,63668139768255964),(318340698841279812,325414936593308252),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10522455885784097,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-9138777142030188),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L2366S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2366S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2366S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L2366S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2366S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2366S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L2366S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2366S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2366S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L2398S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2398S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2398S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L2398S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2398S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2398S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L2398S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2398S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2398S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L2398S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2398S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2398S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L2450S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2450S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2450S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L2458S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2458S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2458S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L2458S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2458S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2458S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L2458S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2458S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2458S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L2458S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2458S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2458S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L2458S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2458S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2458S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L2458S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2458S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2458S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L2458S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2458S6O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2458S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP625L2458S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L2458S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L2458S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0015
