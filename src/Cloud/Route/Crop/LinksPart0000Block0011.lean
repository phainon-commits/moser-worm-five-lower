import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0011
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0011
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,6874,3,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6475212854126486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,6879,0,0),[(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-5381801554707744),(-21757574346970227,-19037877553598949),(-10539007515134609,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,6879,2,0),[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6458161865649292,-4308673026858795),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((0,6966,0,0),[(61310060517579817,63668139768255964),(28296951008113761,30065510446120871),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-12431815674746959,-10763603109415486),(-19717801751941769,-19037877553598949),(-13454503886769358,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1614540466412324)]),((0,6966,1,0),[(61310060517579817,63668139768255964),(28296951008113761,30065510446120871),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-11875106629545272,-10763603109415486),(-20397725950284588,-19037877553598949),(-13992684042240132,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-1174299551606019)]),((0,6975,0,0),[(61310060517579817,63668139768255964),(28296951008113761,31834069884127981),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-9687242798473938,-8610882487532389),(-19887782801527474,-19717801751941769),(-12916323731298583,-10852275022910738),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((0,6975,1,0),[(61310060517579817,66026219018932111),(28296951008113761,31834069884127981),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-9826278646746060,-8610882487532389),(-20397725950284588,-19717801751941769),(-12850426340974958,-10763603109415486),(-4079545190056918,-2719696793371279),(-1076360310941549,-43284996738583)]),((0,6975,2,0),[(61310060517579817,66026219018932111),(28296951008113761,31834069884127981),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-10515027468414727,-8610882487532389),(-20397725950284588,-19717801751941769),(-12916323731298583,-10951811059859089),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]),((0,7015,2,0),[(61310060517579817,66026219018932111),(31834069884127981,33602629322135091),(1768559438007110,3537118876014220),(-19037877553598949,-16318180760227671),(-10437802624308339,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-11090720086765705),(-3399620991714099,-2719696793371279),(-2152720621883098,-468077483959095)]),((0,7139,2,0),[(56593902016227524,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-9527253322431525),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]),((0,7471,0,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-21757574346970227,-19985326468518673),(-14530864197710906,-13992684042240132),(-20833174854943384,-19037877553598949),(-17053875104412047,-15069044353181680),(-3399620991714099,-2719696793371279),(-4305441243766195,-2152720621883098)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L6874S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6874S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6874S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L6879S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6879S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6879S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L6879S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6879S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6879S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L6879S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6879S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6879S5O0.localLedger at h
  simp at h
theorem linksP0L6966S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6966S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6966S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L6966S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6966S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6966S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L6975S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6975S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6975S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L6975S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6975S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6975S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L6975S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L6975S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L6975S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L7015S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7015S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7015S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP0L7076S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7076S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7076S0O0.localLedger at h
  simp at h
theorem linksP0L7076S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7076S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7076S1O0.localLedger at h
  simp at h
theorem linksP0L7139S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7139S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7139S0O0.localLedger at h
  simp at h
theorem linksP0L7139S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7139S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7139S1O0.localLedger at h
  simp at h
theorem linksP0L7139S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7139S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7139S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP0L7471S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L7471S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L7471S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0011
