import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0010
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0010
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,1655,14,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,-1247159146665589),(-2719696793371279,0),(0,2152720621883097)]),((515,1658,0,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1076360310941549,-807270233206162),(-10878787173485114,-8159090380113836),(-2152720621883098,-398188102925768),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1690,4,0),[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3064849426221221),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1690,5,0),[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-2749682480266251),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,1690,6,0),[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3323446116824835),(-5439393586742557,-4079545190056918),(0,1076360310941548)]),((515,1690,7,0),[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3095682870710050),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1690,9,0),[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-3617867681456285),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1690,10,0),[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2858880719999148),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,1690,11,0),[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-2612187223354660),(-1359848396685640,0),(0,1076360310941548)]),((515,1690,12,0),[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(0,3537118876014220),(-6799241983428197,-6119317785085377),(-4305441243766195,-3229080932824647),(-6799241983428197,-5439393586742557),(-4305441243766195,-2968078959732045),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,1691,8,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4091402807587814,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3455508951721907),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1691,9,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-9518938776799475,-8159090380113836),(-4305441243766195,-3061651510197818),(-2719696793371279,-1359848396685640),(0,1076360310941548)]),((515,1691,10,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3548310485931473),(-5439393586742557,-4079545190056918),(0,1076360310941548)]),((515,1691,11,0),[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-8159090380113836,-6799241983428197),(-4305441243766195,-3325156764107295),(-4079545190056918,-2719696793371279),(0,1076360310941548)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L1655S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1655S14O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1655S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L1658S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1658S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1658S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L1690S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1690S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1690S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L1690S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1690S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1690S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L1690S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1690S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1690S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L1690S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1690S7O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1690S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L1690S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1690S8O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1690S8O0.localLedger at h
  simp at h
theorem linksP515L1690S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1690S9O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1690S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L1690S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1690S10O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1690S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L1690S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1690S11O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1690S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L1690S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1690S12O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1690S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L1691S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1691S8O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1691S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L1691S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1691S9O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1691S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L1691S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1691S10O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1691S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L1691S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1691S11O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1691S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L1691S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1691S12O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1691S12O0.localLedger at h
  simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0010
