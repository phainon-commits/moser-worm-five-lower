import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0002
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0002
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,1017,1,0),[(58362461454234633,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-636396817872291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1018,0,0),[(58951981266903670,61310060517579817),(331604894626333137,332489174345336692),(1768559438007110,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-9518938776799475),(-2152720621883098,-19061395350853),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((515,1018,1,0),[(58951981266903670,61310060517579817),(331604894626333137,332489174345336692),(1768559438007110,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-9518938776799475),(-2152720621883098,-320904892168210),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((515,1018,2,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-90378957898011),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1021,1,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1294182491382860),(-4079545190056918,-3399620991714099),(0,1076360310941548)]),((515,1021,2,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(-2152720621883098,-170997714683585),(-4079545190056918,-3399620991714099),(0,1076360310941548)]),((515,1023,3,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-1153484994992223),(-3399620991714099,-2719696793371279),(0,1076360310941548)]),((515,1023,4,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(-2152720621883098,-18803429164197),(-3399620991714099,-2719696793371279),(0,1076360310941548)]),((515,1023,5,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1260231114800010),(-3399620991714099,-2719696793371279),(0,1076360310941548)]),((515,1023,6,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-125548828396043),(-3399620991714099,-2719696793371279),(0,1076360310941548)]),((515,1024,2,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-90423633606315),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1033,1,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1227692067060302),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1033,4,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-272694038301194),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((515,1033,5,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-272694038301194),(-1359848396685640,0),(0,2152720621883097)]),((515,1033,7,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1334665168289308),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1033,8,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,-1441638269518314),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L1017S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1017S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1017S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L1018S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1018S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1018S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L1018S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1018S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1018S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L1018S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1018S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1018S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L1021S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1021S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1021S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L1021S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1021S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1021S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L1023S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1023S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1023S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L1023S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1023S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1023S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L1023S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1023S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1023S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L1023S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1023S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1023S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L1024S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1024S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1024S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L1033S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1033S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1033S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L1033S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1033S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1033S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L1033S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1033S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1033S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L1033S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1033S7O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1033S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP515L1033S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1033S8O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1033S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0002
