import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0008
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0008
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,1627,3,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-741668639306061),(-2719696793371279,-2039772595028460),(0,1076360310941548)]),((515,1633,2,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-87440449213144),(-1359848396685640,-679924198342820),(0,2152720621883097)]),((515,1633,3,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-42452010951504),(-1359848396685640,-679924198342820),(0,2152720621883097)]),((515,1653,0,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1345450388676937),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1715275541725466)]),((515,1653,2,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-767411935352051),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((515,1653,3,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1146767065500067),(-5439393586742557,-4079545190056918),(0,2152720621883097)]),((515,1653,4,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-874385036581057),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((515,1653,7,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-383844318256578),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((515,1653,8,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-372834638463523),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((515,1653,9,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-383844318256578),(-1359848396685640,0),(0,2152720621883097)]),((515,1653,10,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-372834638463523),(-1359848396685640,0),(0,2152720621883097)]),((515,1653,11,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4107764925466007,-2152720621883098),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((515,1653,12,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-981358137810063),(-4079545190056918,-2719696793371279),(0,2152720621883097)]),((515,1653,15,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-3764948760102743,-2152720621883098),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((515,1653,18,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-632208109930866),(-2719696793371279,-1359848396685640),(0,2152720621883097)]),((515,1654,0,0),[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(2652839157010665,3537118876014220),(-5439393586742557,-4759469388399738),(-1614540466412324,-1345450388676937),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1885585106385989)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L1627S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1627S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1627S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L1633S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1633S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1633S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L1633S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1633S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1633S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L1653S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1653S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1653S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L1653S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1653S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1653S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L1653S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1653S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1653S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L1653S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1653S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1653S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L1653S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1653S7O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1653S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L1653S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1653S8O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1653S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L1653S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1653S9O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1653S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L1653S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1653S10O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1653S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L1653S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1653S11O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1653S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L1653S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1653S12O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1653S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L1653S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1653S15O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1653S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L1653S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1653S18O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1653S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP515L1654S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1654S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1654S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0008
