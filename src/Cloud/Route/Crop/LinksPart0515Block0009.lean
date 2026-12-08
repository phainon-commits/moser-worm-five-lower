import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0009
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0009
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,1654,1,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1224693029996444),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((515,1654,2,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-953909238513195),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((515,1654,6,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-667415450377798),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((515,1654,7,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-562599032938347),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((515,1654,8,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-562599032938347),(-1359848396685640,0),(0,2152720621883097)]),((515,1654,9,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4035589877549797,-2152720621883098),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((515,1654,11,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1060882339742201),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((515,1654,14,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4060969282745895,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((515,1654,15,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4060969282745895,-2152720621883098),(-1359848396685640,0),(0,2152720621883097)]),((515,1654,18,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-653655332220315),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((515,1654,19,0),[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1316107455520780),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((515,1655,5,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-4251166022784947,-2152720621883098),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1655,6,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-877413617258471),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1655,11,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-220426341889842),(-2719696793371279,0),(0,2152720621883097)]),((515,1655,12,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,-649805294970868),(-2719696793371279,0),(0,2152720621883097)]),((515,1655,13,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-4759469388399738,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-951918287189927),(-2719696793371279,0),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L1654S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1654S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1654S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L1654S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1654S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1654S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L1654S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1654S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1654S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L1654S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1654S7O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1654S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L1654S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1654S8O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1654S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L1654S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1654S9O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1654S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L1654S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1654S11O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1654S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L1654S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1654S14O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1654S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L1654S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1654S15O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1654S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L1654S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1654S18O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1654S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L1654S19O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1654S19O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1654S19O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L1655S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1655S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1655S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L1655S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1655S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1655S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L1655S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1655S11O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1655S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L1655S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1655S12O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1655S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP515L1655S13O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1655S13O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1655S13O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0009
