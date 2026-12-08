import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0002Block0008
import Cloud.Route.Crop.Target0002
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0002Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((2,1740,5,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-20305412786418613,-16318180760227671),(-8610882487532389,-7034012290131213),(-13598483966856393,-10878787173485114),(-12385628918696469,-10763603109415486),(-5439393586742557,-2719696793371279),(0,1646819386237554)]),((2,1740,6,0),[(66026219018932111,75458536021636699),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-20814643082908710,-16318180760227671),(-8610882487532389,-4993047231993419),(-10878787173485114,-8159090380113836),(-12062507534935652,-10763603109415486),(-5439393586742557,-2719696793371279),(0,1564517364055253)]),((2,1741,0,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-5062410592590269),(-19037877553598949,-16318180760227671),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(0,538180155470774)]),((2,1741,1,0),[(56593902016227524,66026219018932111),(28296951008113761,31834069884127981),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-4912969627739070),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(0,538180155470774)]),((2,1741,4,0),[(66026219018932111,75458536021636699),(28296951008113761,31834069884127981),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-7667451864344189,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(0,2152720621883097)]),((2,1756,1,0),[(66026219018932111,75458536021636699),(28296951008113761,30065510446120871),(0,1768559438007110),(-21757574346970227,-19037877553598949),(-6302262378644473,-4305441243766195),(-21757574346970227,-19037877553598949),(-10437116636013098,-8610882487532389),(-5439393586742557,-2719696793371279),(1076360310941548,1614540466412322)]),((2,1756,2,0),[(66026219018932111,75458536021636699),(28296951008113761,30065510446120871),(0,1768559438007110),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-21757574346970227,-19037877553598949),(-10486721083748807,-8610882487532389),(-5439393586742557,-2719696793371279),(1076360310941548,1614540466412322)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0002.rows batchQueries = true := by native_decide
theorem linksP2L1740S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1740S5O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1740S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP2L1740S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1740S6O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1740S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP2L1741S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1741S0O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1741S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP2L1741S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1741S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1741S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP2L1741S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1741S4O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1741S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP2L1756S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1756S1O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1756S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP2L1756S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P2L1756S2O0.localLedger k = some b → Target0002.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P2L1756S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0002Block0008
