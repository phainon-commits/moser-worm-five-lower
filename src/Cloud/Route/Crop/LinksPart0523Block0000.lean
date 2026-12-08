import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0523Block0000
import Cloud.Route.Crop.Target0523
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0523Block0000
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((523,73,0,0),[(57772941641565597,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(538180155470774,1076360310941548),(-21757574346970227,-16318180760227671),(-2483924705967149,0),(-8159090380113836,-5439393586742557),(0,4305441243766194)]),((523,73,1,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4088464298902948,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]),((523,73,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,1549477503027657),(-16318180760227671,-10878787173485114),(-2302172395373402,0),(-10803419253577083,-5439393586742557),(0,4305441243766194)]),((523,73,3,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-3649754607969950,0),(-5439393586742557,0),(0,4305441243766194)]),((523,73,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4224429773093114,0),(-5439393586742557,0),(0,4305441243766194)]),((523,73,5,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-2687067313351054,0),(-5439393586742557,0),(0,4228953548846815)]),((523,289,2,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-2821429506073876,-264017583403087),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((523,289,3,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-3628476000450550,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((523,289,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-3387603316252445,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((523,289,5,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-4165293546818067,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((523,289,6,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-13598483966856393,-10878787173485114),(-3328758202657312,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((523,308,0,0),[(61310060517579817,62489100142917890),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(1076360310941548,1614540466412322),(-17678029156913310,-16318180760227671),(-2030034641698181,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((523,312,3,0),[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-3467315588505022,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((523,312,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-3136513585795703,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]),((523,312,5,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,3537118876014220),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-4004326249224561,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0523.rows batchQueries = true := by native_decide
theorem linksP523L73S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L73S0O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L73S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP523L73S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L73S1O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L73S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP523L73S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L73S2O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L73S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP523L73S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L73S3O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L73S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP523L73S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L73S4O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L73S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP523L73S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L73S5O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L73S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP523L289S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L289S2O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L289S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP523L289S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L289S3O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L289S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP523L289S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L289S4O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L289S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP523L289S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L289S5O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L289S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP523L289S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L289S6O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L289S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP523L308S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L308S0O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L308S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP523L312S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L312S2O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L312S2O0.localLedger at h
  simp at h
theorem linksP523L312S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L312S3O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L312S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP523L312S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L312S4O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L312S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP523L312S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P523L312S5O0.localLedger k = some b → Target0523.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P523L312S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0523Block0000
