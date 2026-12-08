import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0753Block0006
import Cloud.Route.Crop.Target0753
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0753Block0006
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((753,1318,0,0),[(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(223722768907899423,224607048626902978),(14768956179355086,16318180760227669),(-11000949294961374,-10763603109415486),(10878787173485113,12511590637106349),(-15910996266686266,-14668420703577429),(0,2719696793371278),(-4305441243766195,-3767261088295421)]),((753,1318,1,0),[(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(222838489188895868,224607048626902978),(14691550470687663,16318180760227669),(-11647615040560011,-10763603109415486),(10878787173485113,12528083899805691),(-14772587161518658,-13632424174512166),(0,2719696793371278),(-4305441243766195,-3454007992038097)]),((753,1318,2,0),[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(14728446841138844,16318180760227669),(-11458165537771133,-10763603109415486),(10878787173485113,12670594365262322),(-12771671714147145,-11060226033544794),(0,2719696793371278),(-4305441243766195,-3380280823546310)]),((753,1318,3,0),[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(222838489188895868,224607048626902978),(16318180760227669,19037877553598947),(-11839963420357035,-10763603109415486),(10878787173485113,15830383995084156),(-12916323731298583,-9810469210614137),(0,2719696793371278),(-4305441243766195,-3229080932824647)]),((753,1798,1,0),[(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-11439114230483445,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,1798,2,0),[(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-11572976343503644,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,1798,3,0),[(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-12521244192979611,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,1798,4,0),[(70742377520284405,73100456770960552),(311266461089251372,318340698841279812),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-11967641550656899,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]),((753,1798,5,0),[(70742377520284405,73100456770960552),(318340698841279812,325414936593308252),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-12521244192979611,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]),((753,1798,6,0),[(70742377520284405,73100456770960552),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-4305441243766195,-3229080932824647),(10878787173485113,16318180760227669),(-12449917983521168,-8610882487532389),(0,5439393586742556),(-8610882487532389,-4305441243766195)]),((753,1860,1,0),[(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(219301370312881648,222838489188895868),(12184177503044633,16318180760227669),(-10664425919285443,-8610882487532389),(16318180760227669,20437471297860043),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]),((753,1860,3,0),[(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-10763603109415486,-8610882487532389),(10878787173485113,16318180760227669),(-17173590149994780,-12916323731298583),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0753.rows batchQueries = true := by native_decide
theorem linksP753L1318S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1318S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1318S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP753L1318S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1318S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1318S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP753L1318S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1318S2O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1318S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP753L1318S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1318S3O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1318S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP753L1798S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1798S0O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1798S0O0.localLedger at h
  simp at h
theorem linksP753L1798S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1798S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1798S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP753L1798S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1798S2O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1798S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP753L1798S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1798S3O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1798S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP753L1798S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1798S4O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1798S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP753L1798S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1798S5O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1798S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP753L1798S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1798S6O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1798S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP753L1860S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1860S1O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1860S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP753L1860S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1860S3O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1860S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP753L1860S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1860S5O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1860S5O0.localLedger at h
  simp at h
theorem linksP753L1860S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P753L1860S6O0.localLedger k = some b → Target0753.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P753L1860S6O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0753Block0006
