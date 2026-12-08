import Cloud.Route.SparseInteger
import Cloud.Route.Crop.Part0625Block0028
import Cloud.Route.Crop.Target0625
open WormCoverage WormCoverage.Historical.Later
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace FifthStrict.CloudRoute.Crop.LinksPart0625Block0028
private def batchQueries : List FifthStrict.CropIntegerSnapshot.Entry := [((625,4984,18,0),[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6693056651846009),(8159090380113834,9518938776799473),(-12524940026977816,-11839963420357035),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]),((625,4984,26,0),[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8880831852076677),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]),((625,4985,0,0),[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(7479166181771014,8159090380113834),(-10763603109415486,-9969581745737107),(1359848396685639,2719696793371278),(-1614540466412324,-1479995427544631)]),((625,4985,1,0),[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-10763603109415486,-9937160872451622),(1359848396685639,2719696793371278),(-1614540466412324,-1479995427544631)]),((625,4985,2,0),[(61310060517579817,62489100142917890),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9724732202924049),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((625,4985,8,0),[(61310060517579817,62489100142917890),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-10002002619022592),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((625,4985,9,0),[(61310060517579817,62489100142917890),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9789573228919079),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((625,4986,2,0),[(62489100142917890,63668139768255964),(316572139403272702,318340698841279812),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-7534522176590841,-6531846520160595),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((625,4986,3,0),[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-7281695858117784,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-10208562918091716),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((625,4986,4,0),[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9993706628221005),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((625,4986,5,0),[(62489100142917890,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-7534522176590841,-6728567354763840),(8159090380113834,9518938776799473),(-12751798950287424,-11839963420357035),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((625,4986,10,0),[(62489100142917890,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-7452571795467445,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-10066186479759996),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((625,4986,11,0),[(62489100142917890,63668139768255964),(314803579965265592,316572139403272702),(3537118876014220,4421398595017775),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9841038924308788),(1359848396685639,2719696793371278),(-1614540466412324,-1076360310941549)]),((625,4997,0,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6601573051031396),(7479166181771014,8159090380113834),(-12838618983615903,-11839963420357035),(2889677842956982,3059658892542687),(-2152720621883098,-1076360310941549)]),((625,4997,1,0),[(61310060517579817,63668139768255964),(311266461089251372,313035020527258482),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6620100499610428),(7479166181771014,8159090380113834),(-12817549343119213,-11839963420357035),(2719696793371278,2889677842956982),(-2152720621883098,-1076360310941549)])]
private theorem batchOK : FifthStrict.CloudRoute.SparseInteger.fastBatchLookup Target0625.rows batchQueries = true := by native_decide
theorem linksP625L4984S18O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4984S18O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4984S18O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 0 rfl
  next _ =>
    simp at h
theorem linksP625L4984S26O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4984S26O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4984S26O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 1 rfl
  next _ =>
    simp at h
theorem linksP625L4985S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4985S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4985S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 2 rfl
  next _ =>
    simp at h
theorem linksP625L4985S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4985S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4985S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 3 rfl
  next _ =>
    simp at h
theorem linksP625L4985S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4985S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4985S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 4 rfl
  next _ =>
    simp at h
theorem linksP625L4985S8O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4985S8O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4985S8O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 5 rfl
  next _ =>
    simp at h
theorem linksP625L4985S9O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4985S9O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4985S9O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 6 rfl
  next _ =>
    simp at h
theorem linksP625L4986S2O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4986S2O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4986S2O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 7 rfl
  next _ =>
    simp at h
theorem linksP625L4986S3O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4986S3O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4986S3O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 8 rfl
  next _ =>
    simp at h
theorem linksP625L4986S4O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4986S4O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4986S4O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 9 rfl
  next _ =>
    simp at h
theorem linksP625L4986S5O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4986S5O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4986S5O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 10 rfl
  next _ =>
    simp at h
theorem linksP625L4986S7O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4986S7O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4986S7O0.localLedger at h
  simp at h
theorem linksP625L4986S10O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4986S10O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4986S10O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 11 rfl
  next _ =>
    simp at h
theorem linksP625L4986S11O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4986S11O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4986S11O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 12 rfl
  next _ =>
    simp at h
theorem linksP625L4997S0O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4997S0O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4997S0O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 13 rfl
  next _ =>
    simp at h
theorem linksP625L4997S1O0 : ∀ k b, FifthStrict.CloudRoute.Crop.P625L4997S1O0.localLedger k = some b → Target0625.ledger k = some b := by
  intro k b h
  unfold FifthStrict.CloudRoute.Crop.P625L4997S1O0.localLedger at h
  split at h
  next same =>
    subst k
    simp only [Option.some.injEq] at h
    subst b
    exact FifthStrict.CloudRoute.SparseInteger.lookup_of_fastBatch batchOK 14 rfl
  next _ =>
    simp at h
end FifthStrict.CloudRoute.Crop.LinksPart0625Block0028
