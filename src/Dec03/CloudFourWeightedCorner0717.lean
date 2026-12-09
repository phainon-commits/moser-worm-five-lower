import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0717
def c28121 : Cut := ⟨28121,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-5439393586742557,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f28121 : AnnotatedLeaf := [⟨⟨26226413345145645,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2574330255691690,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13641909201314881,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29614941235775718,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28121 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done)
def c28157 : Cut := ⟨28157,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-5439393586742557,0),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28157 : AnnotatedLeaf := [⟨⟨515815207663658,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨57731097931102738,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6903471960138568,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6907208939022969,[0, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t28157 : CornerProof.Search := (.branch (2,0) (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done) .done)
def c28218 : Cut := ⟨28218,[(62489100142917890,63668139768255964),(332489174345336692,339563412097365133),(0,14148475504056880),(2039772595028458,2719696793371278),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-4305441243766195,-2318194401407735),(0,5439393586742556),(-2152720621883098,0)]⟩
def f28218 : AnnotatedLeaf := [⟨⟨19198660979411130,[0, 2, 7, 1, 3, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5532607944440974,[0, 6, 2, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨33709554501502911,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13616770612572919,[0, 6, 2, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28218 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done) .done)
def c28257 : Cut := ⟨28257,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f28257 : AnnotatedLeaf := [⟨⟨16706026780263118,[0, 9, 2, 3, 5]⟩,.terminal⟩,⟨⟨19487103094145955,[0, 9, 7, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28285896790150906,[0, 6, 7, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨7578567373367955,[0, 6, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28257 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (2,3) .done (.branch (1,0) .done .done))) .done)
def c28286 : Cut := ⟨28286,[(4716158501352293,9432317002704587),(311266461089251372,332489174345336692),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f28286 : AnnotatedLeaf := [⟨⟨18129758322023470,[5, 11, 2, 12, 1, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3141327609538188,[5, 2, 12, 1, 8]⟩,.terminal⟩,⟨⟨43187675752075685,[4, 11, 0, 2, 7, 12, 1, 9]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨7598832354290591,[2, 12, 1, 9, 5, 6]⟩,(.rotate 1 .terminal)⟩]
def t28286 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (2,3) .done (.branch (1,0) .done .done)) .done))
def c28290 : Cut := ⟨28290,[(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,14148475504056880),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098),(0,2719696793371278),(-8610882487532389,0),(0,5439393586742556),(-4305441243766195,0)]⟩
def f28290 : AnnotatedLeaf := [⟨⟨15521122040366527,[0, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨2243657019572243,[2, 7, 1, 3, 4, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨5716897475162679,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨48575917502826485,[0, 2, 7, 1, 4]⟩,.terminal⟩]
def t28290 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done)
def c28302 : Cut := ⟨28302,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f28302 : AnnotatedLeaf := [⟨⟨24134453173538390,[0, 6, 2, 7, 12, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3061795553328299,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30868435872666963,[0, 6, 2, 1, 9, 8, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13992909438394281,[0, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28302 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (2,3) .done (.branch (0,0) .done .done))) .done)
def c28402 : Cut := ⟨28402,[(63668139768255964,66026219018932111),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-6799241983428197,-5439393586742557),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f28402 : AnnotatedLeaf := [⟨⟨16031039302406019,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24353319011818428,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨17323565188409422,[6, 2, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨14349670535294064,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28402 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done)))
def cuts : List Cut := [c28121,c28157,c28218,c28257,c28286,c28290,c28302,c28402]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28121,t28121,c28121.box),(f28157,t28157,c28157.box),(f28218,t28218,c28218.box),(f28257,t28257,c28257.box),(f28286,t28286,c28286.box),(f28290,t28290,c28290.box),(f28302,t28302,c28302.box),(f28402,t28402,c28402.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28121 : FifthStrict.CornerKernel.rawCheck f28121 t28121 c28121.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28121 : StrictCut c28121 := physical c28121 f28121 t28121 check28121
theorem check28157 : FifthStrict.CornerKernel.rawCheck f28157 t28157 c28157.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28157 : StrictCut c28157 := physical c28157 f28157 t28157 check28157
theorem check28218 : FifthStrict.CornerKernel.rawCheck f28218 t28218 c28218.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28218 : StrictCut c28218 := physical c28218 f28218 t28218 check28218
theorem check28257 : FifthStrict.CornerKernel.rawCheck f28257 t28257 c28257.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28257 : StrictCut c28257 := physical c28257 f28257 t28257 check28257
theorem check28286 : FifthStrict.CornerKernel.rawCheck f28286 t28286 c28286.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28286 : StrictCut c28286 := physical c28286 f28286 t28286 check28286
theorem check28290 : FifthStrict.CornerKernel.rawCheck f28290 t28290 c28290.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28290 : StrictCut c28290 := physical c28290 f28290 t28290 check28290
theorem check28302 : FifthStrict.CornerKernel.rawCheck f28302 t28302 c28302.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28302 : StrictCut c28302 := physical c28302 f28302 t28302 check28302
theorem check28402 : FifthStrict.CornerKernel.rawCheck f28402 t28402 c28402.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28402 : StrictCut c28402 := physical c28402 f28402 t28402 check28402
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28121
  · exact area28157
  · exact area28218
  · exact area28257
  · exact area28286
  · exact area28290
  · exact area28302
  · exact area28402
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0717
