import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0577Block0007
import Cloud.Route.Crop.Target0577
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0577Block0007
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((577,555,6,0),[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-2209760692747580),(-679924198342820,0),(-1076360310941549,-538180155470775)]),((577,555,7,0),[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-2295637492170102),(-679924198342820,0),(-1076360310941549,-538180155470775)]),((577,555,8,0),[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-4305441243766195,-2266258169928958),(-679924198342820,0),(-1076360310941549,-538180155470775)]),((577,555,9,0),[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(4079545190056917,5439393586742556),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-4305441243766195,-2355360267260617),(-679924198342820,0),(-1076360310941549,-538180155470775)]),((577,564,0,0),[(58951981266903670,60131020892241743),(330720614907329582,332489174345336692),(3537118876014220,4421398595017775),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4305441243766195,-3258860895288640),(-1359848396685640,0),(-538180155470775,-403635116603082)]),((577,564,1,0),[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-3244086926783044),(-1359848396685640,0),(-538180155470775,0)]),((577,571,7,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-3042516616101046),(-1359848396685640,0),(-538180155470775,0)]),((577,571,8,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-4305441243766195,-2748211784771937),(-1359848396685640,0),(-538180155470775,0)]),((577,571,9,0),[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-4305441243766195,-2833223172490063),(-1359848396685640,0),(-538180155470775,0)]),((577,571,10,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-4305441243766195,-2388144310820053),(-1359848396685640,0),(-538180155470775,0)]),((577,571,12,0),[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,5439393586742556),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-4305441243766195,-2178850867209070),(-1359848396685640,0),(-538180155470775,0)]),((577,575,0,0),[(59836260985907224,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-2959990855089260,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3309585838611639),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,575,1,0),[(59541501079572706,59836260985907224),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-2959990855089260,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3280646067694127),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,575,2,0),[(59836260985907224,60131020892241743),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(0,679924198342819),(-2959990855089260,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3313578549897281),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,575,3,0),[(59541501079572706,59836260985907224),(327183496031315362,328952055469322472),(3537118876014220,5305678314021330),(0,679924198342819),(-2959990855089260,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3285314679211844),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]),((577,576,0,0),[(60131020892241743,61310060517579817),(328952055469322472,330720614907329582),(3537118876014220,5305678314021330),(0,339962099171409),(-3094535893956954,-2959990855089260),(-5439393586742557,-4079545190056918),(-4305441243766195,-3374929826613054),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0577.rows batchQueries = true := by native_decide
theorem linksP577L555S6O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L555S6O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L555S6O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP577L555S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L555S7O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L555S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP577L555S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L555S8O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L555S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP577L555S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L555S9O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L555S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP577L564S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L564S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L564S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP577L564S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L564S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L564S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP577L571S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L571S7O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L571S7O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP577L571S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L571S8O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L571S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP577L571S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L571S9O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L571S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP577L571S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L571S10O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L571S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP577L571S12O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L571S12O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L571S12O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP577L575S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L575S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L575S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP577L575S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L575S1O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L575S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP577L575S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L575S2O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L575S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP577L575S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L575S3O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L575S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
theorem linksP577L576S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P577L576S0O0.localLedger k = some b → Target0577.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P577L576S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 15 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0577Block0007
