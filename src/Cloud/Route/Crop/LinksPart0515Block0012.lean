import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0012
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0012
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,1757,1,0),[(63668139768255964,64257659580925000),(334257733783343802,336026293221350912),(0,1768559438007110),(-10878787173485114,-10198862975142295),(-2152720621883098,-1883630544147711),(-10878787173485114,-9518938776799475),(-3229080932824647,-2298114832253126),(-4079545190056918,-2719696793371279),(0,1076360310941548)]),((515,1763,0,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-68753753351288),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1784,0,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-9518938776799475,-8159090380113836),(-2152720621883098,-244255067662245),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1784,1,0),[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-9518938776799475),(-2152720621883098,-137282687009179),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1790,2,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-2152720621883098,-609862329443764),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((515,1790,5,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-1029331201616754),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1790,10,0),[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(0,3537118876014220),(-6119317785085377,-5439393586742557),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-648951412481519),(-2719696793371279,0),(0,2152720621883097)]),((515,1801,0,0),[(62489100142917890,63078619955586927),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-4759469388399738,-4079545190056918),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2048162891206243)]),((515,1844,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2295783048510058),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1844,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-5915689959877619,-4305441243766195),(-16318180760227671,-13598483966856393),(-4305441243766195,-2510904510326829),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1844,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2224231298782277),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1844,5,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-4305441243766195,-2709861292073071),(-2719696793371279,0),(0,2152720621883097)]),((515,1854,2,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-21757574346970227,-19037877553598949),(-4305441243766195,-1200745409193879),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1854,3,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-4305441243766195,-73873445407683),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1854,4,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-965000343387513),(-5439393586742557,-2719696793371279),(0,2152720621883097)]),((515,1854,5,0),[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-16318180760227671,-13598483966856393),(-4305441243766195,-457191743227785),(-5439393586742557,-2719696793371279),(0,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L1757S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1757S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1757S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L1763S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1763S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1763S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L1784S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1784S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1784S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L1784S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1784S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1784S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L1790S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1790S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1790S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L1790S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1790S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1790S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L1790S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1790S10O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1790S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L1801S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1801S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1801S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L1844S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1844S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1844S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L1844S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1844S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1844S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L1844S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1844S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1844S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L1844S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1844S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1844S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L1854S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1854S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1854S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L1854S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1854S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1854S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L1854S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1854S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1854S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP515L1854S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1854S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1854S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0012
