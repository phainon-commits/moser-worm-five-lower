import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0513Block0038
import Cloud.Route.Crop.Target0513
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0513Block0038
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((513,8054,8,0),[(60131020892241743,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,-1140595332570719),(-2719696793371279,-2039772595028460),(-538180155470775,0)]),((513,8069,1,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-2152720621883098,-553589671955785),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8069,6,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-513790821616756),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8069,7,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,-473648977130107),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8069,15,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,-101575987435565),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8069,16,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-659155488373230),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8069,17,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-4079545190056918,-2719696793371279),(-1614540466412324,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,-739309473677259),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8073,1,0),[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,5305678314021330),(-2719696793371279,-2039772595028460),(-2152720621883098,-1883630544147711),(-6799241983428197,-5439393586742557),(-4305441243766195,-2230829612668330),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8073,5,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,-182029011754852),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8073,9,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,-236926089772647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8073,11,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-2152720621883098,-257461783497516),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8073,14,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-2152720621883098,-207379593913335),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8074,5,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,-67585699751934),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8074,6,0),[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-2152720621883098,-557854760946890),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8074,8,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-2152720621883098,-352667159044188),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]),((513,8074,11,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-2152720621883098,-441194236775425),(-2719696793371279,-1359848396685640),(-1076360310941549,0)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0513.rows batchQueries = true := by native_decide
theorem linksP513L8054S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8054S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8054S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP513L8069S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8069S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8069S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP513L8069S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8069S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8069S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP513L8069S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8069S7O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8069S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP513L8069S15O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8069S15O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8069S15O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP513L8069S16O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8069S16O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8069S16O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP513L8069S17O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8069S17O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8069S17O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP513L8073S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8073S1O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8073S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP513L8073S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8073S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8073S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP513L8073S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8073S9O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8073S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP513L8073S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8073S11O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8073S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP513L8073S14O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8073S14O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8073S14O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP513L8074S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8074S5O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8074S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP513L8074S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8074S6O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8074S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP513L8074S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8074S8O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8074S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP513L8074S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P513L8074S11O0.localLedger k = some b → Target0513.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P513L8074S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0513Block0038
