import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0770Block0007
import Cloud.Route.Crop.Target0770
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0770Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((770,3136,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-4305441243766195,-1030628238309437),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,3136,2,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-1301772317762875),(-2719696793371279,0),(0,2152720621883097)]),((770,3136,3,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-2152720621883098,-1614540466412324),(-10878787173485114,-8159090380113836),(-4305441243766195,-1301733406662094),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,3136,5,0),[(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,-1337439385659769),(-5439393586742557,0),(0,2152720621883097)]),((770,3143,0,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-344434578925355),(-2719696793371279,0),(0,2152720621883097)]),((770,3143,1,0),[(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-344407197039620),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,3864,0,0),[(61310060517579817,62489100142917890),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-220110009052016),(-2719696793371279,0),(0,2152720621883097)]),((770,3864,1,0),[(61310060517579817,62489100142917890),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-220084788894102),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((770,4198,1,0),[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(5305678314021330,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-5861473105547540),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((770,4198,2,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-5543749556156104),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((770,4198,3,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-5613474645875025),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((770,4198,4,0),[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(5305678314021330,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-5613476087026905),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((770,4274,0,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,5305678314021330),(-10878787173485114,-8159090380113836),(-8072702332061615,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-5380062084387667),(-1359848396685640,0),(0,538180155470774)]),((770,4274,1,0),[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-5275128213069934),(-1359848396685640,0),(0,1076360310941548)]),((770,4274,2,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-5249879232119044),(-1359848396685640,0),(0,1076360310941548)]),((770,4274,3,0),[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-5249879232119044),(-1359848396685640,0),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0770.rows batchQueries = true := by native_decide
theorem linksP770L3136S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3136S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3136S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP770L3136S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3136S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3136S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP770L3136S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3136S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3136S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP770L3136S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3136S5O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3136S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP770L3143S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3143S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3143S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP770L3143S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3143S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3143S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP770L3864S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3864S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3864S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP770L3864S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L3864S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L3864S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP770L4198S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4198S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4198S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP770L4198S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4198S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4198S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP770L4198S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4198S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4198S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP770L4198S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4198S4O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4198S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP770L4274S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4274S0O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4274S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP770L4274S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4274S1O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4274S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP770L4274S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4274S2O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4274S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP770L4274S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P770L4274S3O0.localLedger k = some b → Target0770.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P770L4274S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0770Block0007
