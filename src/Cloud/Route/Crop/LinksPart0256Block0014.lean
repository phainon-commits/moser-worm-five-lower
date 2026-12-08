import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0256Block0014
import Cloud.Route.Crop.Target0256
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0256Block0014
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((256,6692,0,0),[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(-8159090380113836,-5439393586742557),(-11397148608291696,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6692,2,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12557417105186650,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6692,3,0),[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-11428705511024666,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6692,6,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12231790278881135,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6692,7,0),[(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12376878965052443,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6692,9,0),[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12863711599587730,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]),((256,6783,0,0),[(61310060517579817,63668139768255964),(152096111668611465,155633230544625685),(5305678314021330,6189958033024885),(-19037877553598949,-16318180760227671),(-11032693187150874,-10763603109415486),(-13598483966856393,-12238635570170754),(-14601149174935501,-12916323731298583),(-4079545190056918,-2719696793371279),(-1614540466412324,-1345450388676937)]),((256,6853,0,0),[(61310060517579817,66026219018932111),(152096111668611465,155633230544625685),(2652839157010665,3537118876014220),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-16318180760227671,-13598483966856393),(-14520108160648864,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,-270643999750815)]),((256,6853,4,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-5439393586742557,-4079545190056918),(-2152720621883098,-144520151754349)]),((256,6853,5,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-11197688864539069),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((256,6853,6,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-12916323731298583,-11320866277515324),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]),((256,6865,0,0),[(61310060517579817,66026219018932111),(152096111668611465,155633230544625685),(2652839157010665,3537118876014220),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-16318180760227671,-13598483966856393),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-222008726654915)]),((256,6865,1,0),[(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-15023946387377103,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-449805119262957)]),((256,6865,4,0),[(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10763603109415486,-9687242798473938),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(-4079545190056918,-2719696793371279),(-2152720621883098,-252948095806980)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0256.rows batchQueries = true := by native_decide
theorem linksP256L6692S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6692S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6692S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP256L6692S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6692S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6692S1O0.localLedger at h
  simp at h
theorem linksP256L6692S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6692S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6692S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP256L6692S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6692S3O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6692S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP256L6692S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6692S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6692S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP256L6692S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6692S7O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6692S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP256L6692S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6692S9O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6692S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP256L6783S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6783S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6783S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP256L6853S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6853S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6853S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP256L6853S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6853S2O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6853S2O0.localLedger at h
  simp at h
theorem linksP256L6853S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6853S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6853S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP256L6853S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6853S5O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6853S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP256L6853S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6853S6O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6853S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP256L6865S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6865S0O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6865S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP256L6865S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6865S1O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6865S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP256L6865S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P256L6865S4O0.localLedger k = some b → Target0256.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P256L6865S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0256Block0014
