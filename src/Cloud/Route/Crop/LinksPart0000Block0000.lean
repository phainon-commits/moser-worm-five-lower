import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0000Block0000
import Cloud.Route.Crop.Target0000
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0000Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((0,206,0,0),[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14265644693639266,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((0,206,2,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(0,7074237752028440),(-24477271140341506,-23117422743655867),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9519040197863082),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((0,208,0,0),[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8914938152486709),(-19037877553598949,-16318180760227671),(-14026196588075291,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((0,208,1,0),[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-19037877553598949),(-14166298888739175,-12916323731298583),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]),((0,208,3,0),[(61310060517579817,66026219018932111),(28296951008113761,35371188760142201),(3537118876014220,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9758603595577518),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]),((0,238,0,0),[(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(1768559438007110,3537118876014220),(-23117422743655867,-21757574346970227),(-9071785917429068,-8610882487532389),(-21243413869896056,-19037877553598949),(-11918947190333888,-10907724782674804),(-6799241983428197,-5439393586742557),(-1076360310941549,-538180155470775)]),((0,238,1,0),[(63668139768255964,66026219018932111),(28296951008113761,35371188760142201),(0,3537118876014220),(-23117422743655867,-21757574346970227),(-9584122616798139,-8610882487532389),(-19037877553598949,-16318180760227671),(-12454029589836972,-10763603109415486),(-6799241983428197,-5439393586742557),(-1076360310941549,0)]),((0,246,1,0),[(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-14066757087183300,-12916323731298583),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)]),((0,246,6,0),[(63668139768255964,66026219018932111),(28296951008113761,31834069884127981),(5305678314021330,7074237752028440),(-23117422743655867,-21757574346970227),(-10705327971389192,-9687242798473938),(-21757574346970227,-19037877553598949),(-12916323731298583,-11476231097172381),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0000.rows batchQueries = true := by native_decide
theorem linksP0L206S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L206S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L206S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP0L206S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L206S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L206S1O0.localLedger at h
  simp at h
theorem linksP0L206S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L206S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L206S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP0L208S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L208S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L208S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP0L208S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L208S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L208S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP0L208S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L208S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L208S2O0.localLedger at h
  simp at h
theorem linksP0L208S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L208S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L208S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP0L238S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L238S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L238S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP0L238S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L238S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L238S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP0L246S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S0O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S0O0.localLedger at h
  simp at h
theorem linksP0L246S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S1O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP0L246S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S2O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S2O0.localLedger at h
  simp at h
theorem linksP0L246S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S3O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S3O0.localLedger at h
  simp at h
theorem linksP0L246S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S4O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S4O0.localLedger at h
  simp at h
theorem linksP0L246S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S5O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S5O0.localLedger at h
  simp at h
theorem linksP0L246S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P0L246S6O0.localLedger k = some b → Target0000.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P0L246S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0000Block0000
