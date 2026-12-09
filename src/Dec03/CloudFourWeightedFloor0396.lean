import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0396
def c34763 : Cut := ⟨34763,[(66026219018932111,67205258644270184),(337794852659358022,339563412097365133),(0,3537118876014220),(5439393586742556,6799241983428195),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-2152720621883098,0)]⟩
def f34763 : AnnotatedLeaf := [⟨⟨15885932417580391,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨31420951197316594,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24750710423030949,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t34763 : CornerProof.Search := .done
def c34766 : Cut := ⟨34766,[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,6189958033024885),(2039772595028458,2379734694199868),(-5919981710178518,-5650891632443131),(-1699810495857050,-1359848396685640),(-7265432098855454,-6996342021120067),(0,339962099171409),(-1614540466412324,-1076360310941549)]⟩
def f34766 : AnnotatedLeaf := [⟨⟨11014658468399871,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15006083598045475,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨46036851971482588,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t34766 : CornerProof.Search := .done
def c34767 : Cut := ⟨34767,[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(2379734694199868,2719696793371278),(-5919981710178518,-5785436671310825),(-2039772595028460,-1359848396685640),(-7265432098855454,-6996342021120067),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f34767 : AnnotatedLeaf := [⟨⟨11014658468399871,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15006083598045475,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46036851971482588,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 7 .terminal)⟩]
def t34767 : CornerProof.Search := .done
def c34768 : Cut := ⟨34768,[(66026219018932111,67205258644270184),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(3399620991714097,3739583090885507),(-6458161865649292,-5919981710178518),(-1529829446271345,-1359848396685640),(-8072702332061615,-7534522176590841),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f34768 : AnnotatedLeaf := [⟨⟨36498073613345448,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1666152078429958,[2, 7, 10, 1, 8, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33893368346152528,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34768 : CornerProof.Search := .done
def c34775 : Cut := ⟨34775,[(66026219018932111,68384298269608258),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8207247370929309,-8072702332061615),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f34775 : AnnotatedLeaf := [⟨⟨34452011921581351,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19874989502627194,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨17730592613719389,[0, 6, 2, 7, 1, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t34775 : CornerProof.Search := .done
def c34782 : Cut := ⟨34782,[(66026219018932111,70742377520284405),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6727251943384680,-6458161865649292),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f34782 : AnnotatedLeaf := [⟨⟨284035183026823,[0, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3668896203422966,[0, 9, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨68104662651478145,[0, 9, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t34782 : CornerProof.Search := .done
def c34785 : Cut := ⟨34785,[(66026219018932111,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(10878787173485113,16318180760227669),(-9687242798473938,-8610882487532389),(0,10878787173485113),(-8610882487532389,-7534522176590841),(-5439393586742557,0),(-8610882487532389,0)]⟩
def f34785 : AnnotatedLeaf := [⟨⟨2381861753311074,[2, 7, 1, 8, 5, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨2765525567294588,[0, 6, 2, 1, 3, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨66910206717322272,[0, 6, 2, 7, 1, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t34785 : CornerProof.Search := .done
def c34786 : Cut := ⟨34786,[(68384298269608258,69563337894946331),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-8072702332061615,-7534522176590841),(9518938776799473,10878787173485113),(-12916323731298583,-11449205175952516),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f34786 : AnnotatedLeaf := [⟨⟨14574872724751223,[0, 9, 7, 10, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨34413246809486391,[0, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23069474503690320,[0, 9, 2, 8, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t34786 : CornerProof.Search := .done
def c34787 : Cut := ⟨34787,[(68384298269608258,69563337894946331),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8745427526400083,-8610882487532389),(9518938776799473,10878787173485113),(-12916323731298583,-12647233653563196),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f34787 : AnnotatedLeaf := [⟨⟨1676466690670924,[0, 9, 2, 8, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨27965326705850493,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42415800641406518,[0, 9, 2, 8, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t34787 : CornerProof.Search := .done
def c34788 : Cut := ⟨34788,[(68384298269608258,69563337894946331),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-6458161865649292,-5919981710178518),(-1359848396685640,0),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f34788 : AnnotatedLeaf := [⟨⟨36498073613345448,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1666152078429958,[2, 7, 10, 1, 8, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33893368346152528,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t34788 : CornerProof.Search := .done
def c34795 : Cut := ⟨34795,[(70742377520284405,75458536021636699),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,11218749272656522),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f34795 : AnnotatedLeaf := [⟨⟨26937108262721358,[0, 6, 7, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨29734619040290367,[0, 9, 6, 7, 8, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15385866734916210,[0, 9, 6, 7, 10, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t34795 : CornerProof.Search := .done
def c34806 : Cut := ⟨34806,[(9432317002704587,14148475504056880),(258209677949038070,261746796825052290),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(8610882487532388,10763603109415485),(10878787173485113,12238635570170752),(10763603109415485,12916323731298582),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f34806 : AnnotatedLeaf := [⟨⟨25334449688157433,[0, 9, 7, 1, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨13047697695596651,[0, 9, 2, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33675446654173850,[0, 9, 2, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t34806 : CornerProof.Search := .done
def c34813 : Cut := ⟨34813,[(16506554754733027,18864634005409174),(325414936593308252,339563412097365133),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-4305441243766195,-505125895933695),(-5439393586742557,0),(0,4305441243766194)]⟩
def f34813 : AnnotatedLeaf := [⟨⟨26575420960992610,[5, 2, 3, 1, 9, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1372687006301767,[2, 7, 1, 9, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨44109486070633557,[2, 7, 12, 1, 4, 0]⟩,(.rotate 4 .terminal)⟩]
def t34813 : CornerProof.Search := .done
def c34814 : Cut := ⟨34814,[(56593902016227524,58951981266903670),(318340698841279812,321877817717294032),(219301370312881648,226375608064910089),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f34814 : AnnotatedLeaf := [⟨⟨2017087549374227,[0, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨23466691774651616,[11, 2, 1, 4]⟩,.terminal⟩,⟨⟨46573814713902091,[0, 2, 12, 1, 4, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t34814 : CornerProof.Search := .done
def c34817 : Cut := ⟨34817,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f34817 : AnnotatedLeaf := [⟨⟨45495999343964135,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨154393555347019,[0, 9, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26407201138616780,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t34817 : CornerProof.Search := .done
def c34819 : Cut := ⟨34819,[(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f34819 : AnnotatedLeaf := [⟨⟨5050571380724078,[2, 1, 11, 8, 4, 0, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15207364221992076,[4, 9, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨51799658435211780,[6, 7, 1, 8, 4, 0, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t34819 : CornerProof.Search := .done
def c34828 : Cut := ⟨34828,[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-16318180760227671,-10878787173485114),(-16166464216556753,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f34828 : AnnotatedLeaf := [⟨⟨4851198111134868,[0, 5, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨36441627729401401,[0, 5, 6, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨30764768197391665,[9, 2, 10, 1, 8, 12]⟩,.terminal⟩]
def t34828 : CornerProof.Search := .done
def c34830 : Cut := ⟨34830,[(56593902016227524,58951981266903670),(382008838609535774,389083076361564214),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-12916323731298583,-8789836081173701),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f34830 : AnnotatedLeaf := [⟨⟨29983081004142354,[0, 9, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41453489775658876,[6, 7, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨621023258126705,[0, 6, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t34830 : CornerProof.Search := .done
def cuts : List Cut := [c34763,c34766,c34767,c34768,c34775,c34782,c34785,c34786,c34787,c34788,c34795,c34806,c34813,c34814,c34817,c34819,c34828,c34830]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f34763,t34763,c34763.box),(f34766,t34766,c34766.box),(f34767,t34767,c34767.box),(f34768,t34768,c34768.box),(f34775,t34775,c34775.box),(f34782,t34782,c34782.box),(f34785,t34785,c34785.box),(f34786,t34786,c34786.box),(f34787,t34787,c34787.box),(f34788,t34788,c34788.box),(f34795,t34795,c34795.box),(f34806,t34806,c34806.box),(f34813,t34813,c34813.box),(f34814,t34814,c34814.box),(f34817,t34817,c34817.box),(f34819,t34819,c34819.box),(f34828,t34828,c34828.box),(f34830,t34830,c34830.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check34763 : FifthStrict.CornerKernel.rawCheck f34763 t34763 c34763.box = true := check_of_batch batchCheckOK 0 rfl
theorem area34763 : StrictCut c34763 := physical c34763 f34763 t34763 check34763
theorem check34766 : FifthStrict.CornerKernel.rawCheck f34766 t34766 c34766.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34766 : StrictCut c34766 := physical c34766 f34766 t34766 check34766
theorem check34767 : FifthStrict.CornerKernel.rawCheck f34767 t34767 c34767.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34767 : StrictCut c34767 := physical c34767 f34767 t34767 check34767
theorem check34768 : FifthStrict.CornerKernel.rawCheck f34768 t34768 c34768.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34768 : StrictCut c34768 := physical c34768 f34768 t34768 check34768
theorem check34775 : FifthStrict.CornerKernel.rawCheck f34775 t34775 c34775.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34775 : StrictCut c34775 := physical c34775 f34775 t34775 check34775
theorem check34782 : FifthStrict.CornerKernel.rawCheck f34782 t34782 c34782.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34782 : StrictCut c34782 := physical c34782 f34782 t34782 check34782
theorem check34785 : FifthStrict.CornerKernel.rawCheck f34785 t34785 c34785.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34785 : StrictCut c34785 := physical c34785 f34785 t34785 check34785
theorem check34786 : FifthStrict.CornerKernel.rawCheck f34786 t34786 c34786.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34786 : StrictCut c34786 := physical c34786 f34786 t34786 check34786
theorem check34787 : FifthStrict.CornerKernel.rawCheck f34787 t34787 c34787.box = true := check_of_batch batchCheckOK 8 rfl
theorem area34787 : StrictCut c34787 := physical c34787 f34787 t34787 check34787
theorem check34788 : FifthStrict.CornerKernel.rawCheck f34788 t34788 c34788.box = true := check_of_batch batchCheckOK 9 rfl
theorem area34788 : StrictCut c34788 := physical c34788 f34788 t34788 check34788
theorem check34795 : FifthStrict.CornerKernel.rawCheck f34795 t34795 c34795.box = true := check_of_batch batchCheckOK 10 rfl
theorem area34795 : StrictCut c34795 := physical c34795 f34795 t34795 check34795
theorem check34806 : FifthStrict.CornerKernel.rawCheck f34806 t34806 c34806.box = true := check_of_batch batchCheckOK 11 rfl
theorem area34806 : StrictCut c34806 := physical c34806 f34806 t34806 check34806
theorem check34813 : FifthStrict.CornerKernel.rawCheck f34813 t34813 c34813.box = true := check_of_batch batchCheckOK 12 rfl
theorem area34813 : StrictCut c34813 := physical c34813 f34813 t34813 check34813
theorem check34814 : FifthStrict.CornerKernel.rawCheck f34814 t34814 c34814.box = true := check_of_batch batchCheckOK 13 rfl
theorem area34814 : StrictCut c34814 := physical c34814 f34814 t34814 check34814
theorem check34817 : FifthStrict.CornerKernel.rawCheck f34817 t34817 c34817.box = true := check_of_batch batchCheckOK 14 rfl
theorem area34817 : StrictCut c34817 := physical c34817 f34817 t34817 check34817
theorem check34819 : FifthStrict.CornerKernel.rawCheck f34819 t34819 c34819.box = true := check_of_batch batchCheckOK 15 rfl
theorem area34819 : StrictCut c34819 := physical c34819 f34819 t34819 check34819
theorem check34828 : FifthStrict.CornerKernel.rawCheck f34828 t34828 c34828.box = true := check_of_batch batchCheckOK 16 rfl
theorem area34828 : StrictCut c34828 := physical c34828 f34828 t34828 check34828
theorem check34830 : FifthStrict.CornerKernel.rawCheck f34830 t34830 c34830.box = true := check_of_batch batchCheckOK 17 rfl
theorem area34830 : StrictCut c34830 := physical c34830 f34830 t34830 check34830
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area34763
  · exact area34766
  · exact area34767
  · exact area34768
  · exact area34775
  · exact area34782
  · exact area34785
  · exact area34786
  · exact area34787
  · exact area34788
  · exact area34795
  · exact area34806
  · exact area34813
  · exact area34814
  · exact area34817
  · exact area34819
  · exact area34828
  · exact area34830
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0396
