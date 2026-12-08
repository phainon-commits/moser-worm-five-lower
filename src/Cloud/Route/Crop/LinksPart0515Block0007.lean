import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0515Block0007
import Cloud.Route.Crop.Target0515
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0515Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((515,1565,0,0),[(59541501079572706,60131020892241743),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-2152720621883098,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-1134942414318443),(-4589488338814033,-4419507289228328),(0,1076360310941548)]),((515,1565,1,0),[(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-10878787173485114,-10198862975142295),(-1981774068091279,-1076360310941549),(-12238635570170754,-10878787173485114),(-2152720621883098,-1461795660874484),(-4589488338814033,-4419507289228328),(0,1076360310941548)]),((515,1597,2,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-8159090380113836,-7479166181771017),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-940146238051951),(-4759469388399738,-4079545190056918),(0,2152720621883097)]),((515,1597,4,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-8159090380113836,-7479166181771017),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1044979949313971),(-4759469388399738,-4079545190056918),(0,2152720621883097)]),((515,1597,6,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-7479166181771017),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-812104937478136),(-4759469388399738,-4079545190056918),(0,2152720621883097)]),((515,1597,7,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-8159090380113836,-7479166181771017),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-475198935977863),(-4759469388399738,-4079545190056918),(0,2152720621883097)]),((515,1598,3,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-7479166181771017,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-940146958627891),(-4759469388399738,-4079545190056918),(0,2152720621883097)]),((515,1598,5,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-7479166181771017,-6799241983428197),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1044980669889911),(-4759469388399738,-4079545190056918),(0,2152720621883097)]),((515,1598,7,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(-7479166181771017,-6799241983428197),(-1076360310941549,0),(-9518938776799475,-8159090380113836),(-2152720621883098,-436888074955718),(-4759469388399738,-4079545190056918),(0,2152720621883097)]),((515,1604,11,0),[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(1768559438007110,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-1111991350041423),(-3399620991714099,-2719696793371279),(0,1076360310941548)]),((515,1618,1,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-10878787173485114,-9518938776799475),(-2152720621883098,-655719061713561),(-4079545190056918,-2719696793371279),(1076360310941548,1614540466412322)]),((515,1618,3,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-784775653787371),(-4079545190056918,-2719696793371279),(1076360310941548,1614540466412322)]),((515,1622,25,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-170674176086355),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(0,1076360310941548)]),((515,1623,25,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-2152720621883098,-181480653464223),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]),((515,1623,27,0),[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-678340822785828),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)]),((515,1623,30,0),[(58951981266903670,60131020892241743),(336026293221350912,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-367412304512169),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,-2039772595028460),(1076360310941548,2152720621883097)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0515.rows batchQueries = true := by native_decide
theorem linksP515L1565S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1565S0O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1565S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP515L1565S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1565S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1565S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP515L1597S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1597S2O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1597S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP515L1597S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1597S4O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1597S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP515L1597S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1597S6O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1597S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP515L1597S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1597S7O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1597S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP515L1598S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1598S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1598S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP515L1598S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1598S5O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1598S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP515L1598S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1598S7O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1598S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP515L1604S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1604S11O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1604S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP515L1618S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1618S1O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1618S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP515L1618S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1618S3O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1618S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP515L1622S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1622S25O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1622S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP515L1623S25O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1623S25O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1623S25O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP515L1623S27O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1623S27O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1623S27O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP515L1623S30O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P515L1623S30O0.localLedger k = some b → Target0515.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P515L1623S30O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0515Block0007
