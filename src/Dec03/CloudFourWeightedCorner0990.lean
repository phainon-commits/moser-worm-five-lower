import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0990
def c15831 : Cut := ⟨15831,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f15831 : AnnotatedLeaf := [⟨⟨15549919482014693,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6802199839577061,[4, 9, 6, 2, 7, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21246034532533620,[2, 1, 8, 4, 12, 0, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨28459440183802560,[4, 0, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t15831 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (0,0) .done (.branch (2,0) (.branch (0,3) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done)) .done) .done)
def c16049 : Cut := ⟨16049,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f16049 : AnnotatedLeaf := [⟨⟨22316249650056676,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10376683959882804,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8494270610731169,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨30870389817257286,[4, 0, 9, 6, 2, 7, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩]
def t16049 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (0,1) (.branch (1,0) (.branch (2,1) .done (.branch (1,3) .done .done)) .done) .done))))
def c16264 : Cut := ⟨16264,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(-4079545190056918,-2719696793371279),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f16264 : AnnotatedLeaf := [⟨⟨28595571606631796,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨21907934766721349,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5956582572436548,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨15597505092138242,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t16264 : CornerProof.Search := (.branch (0,1) (.branch (0,3) (.branch (1,1) .done (.branch (2,0) (.branch (1,3) (.branch (2,1) (.branch (0,0) .done .done) .done) .done) .done)) .done) .done)
def c18626 : Cut := ⟨18626,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f18626 : AnnotatedLeaf := [⟨⟨14037305981541188,[2, 3, 5, 0, 11]⟩,.terminal⟩,⟨⟨16484762264660690,[7, 12, 3, 4, 0, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2929144004958794,[0, 7, 8, 3, 5, 10]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨38606381786767263,[0, 2, 12, 3, 5, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t18626 : CornerProof.Search := (.branch (0,0) (.branch (2,1) .done (.branch (1,1) (.branch (2,0) (.branch (0,1) .done (.branch (2,3) .done (.branch (0,3) .done .done))) .done) .done)) .done)
def c18627 : Cut := ⟨18627,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f18627 : AnnotatedLeaf := [⟨⟨14037305981541188,[2, 3, 5, 0, 11]⟩,.terminal⟩,⟨⟨16484762264660690,[7, 12, 3, 4, 0, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2929144004958794,[0, 7, 8, 3, 5, 10]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨38606381786767263,[0, 2, 12, 3, 5, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t18627 : CornerProof.Search := (.branch (0,0) (.branch (2,1) .done (.branch (1,1) (.branch (0,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)) .done)) .done)
def c19108 : Cut := ⟨19108,[(4716158501352293,9432317002704587),(120262041784483484,127336279536511924),(0,21222713256085320),(-2719696793371279,0),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,12916323731298582),(-8159090380113836,0),(0,8610882487532388)]⟩
def f19108 : AnnotatedLeaf := [⟨⟨19873988838818,[0, 2, 5, 1, 6, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5322009244038980,[2, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨54027929190400294,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12687781614649842,[0, 2, 8, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t19108 : CornerProof.Search := (.branch (0,3) (.branch (0,0) (.branch (1,1) .done (.branch (1,3) (.branch (0,1) .done .done) .done)) (.branch (1,3) .done (.branch (0,1) .done .done))) .done)
def c19634 : Cut := ⟨19634,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f19634 : AnnotatedLeaf := [⟨⟨13850554545283178,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨12713765366887136,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨15378173088929053,[6, 2, 7, 10, 1, 11, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨30115101036828567,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t19634 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) (.branch (1,1) .done (.branch (1,3) (.branch (1,0) (.branch (2,3) .done (.branch (0,0) .done .done)) .done) .done)) .done))
def c19636 : Cut := ⟨19636,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-4305441243766195,-1076360310941549)]⟩
def f19636 : AnnotatedLeaf := [⟨⟨26383093883860327,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨23263802210274170,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9748500318511365,[6, 2, 7, 10, 1, 11, 3, 8, 12, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12662197625282072,[0, 9, 6, 2, 7, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t19636 : CornerProof.Search := (.branch (0,1) (.branch (0,3) .done (.branch (1,1) .done (.branch (2,3) (.branch (1,0) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done))) .done)
def cuts : List Cut := [c15831,c16049,c16264,c18626,c18627,c19108,c19634,c19636]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15831,t15831,c15831.box),(f16049,t16049,c16049.box),(f16264,t16264,c16264.box),(f18626,t18626,c18626.box),(f18627,t18627,c18627.box),(f19108,t19108,c19108.box),(f19634,t19634,c19634.box),(f19636,t19636,c19636.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15831 : FifthStrict.CornerKernel.rawCheck f15831 t15831 c15831.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15831 : StrictCut c15831 := physical c15831 f15831 t15831 check15831
theorem check16049 : FifthStrict.CornerKernel.rawCheck f16049 t16049 c16049.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16049 : StrictCut c16049 := physical c16049 f16049 t16049 check16049
theorem check16264 : FifthStrict.CornerKernel.rawCheck f16264 t16264 c16264.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16264 : StrictCut c16264 := physical c16264 f16264 t16264 check16264
theorem check18626 : FifthStrict.CornerKernel.rawCheck f18626 t18626 c18626.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18626 : StrictCut c18626 := physical c18626 f18626 t18626 check18626
theorem check18627 : FifthStrict.CornerKernel.rawCheck f18627 t18627 c18627.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18627 : StrictCut c18627 := physical c18627 f18627 t18627 check18627
theorem check19108 : FifthStrict.CornerKernel.rawCheck f19108 t19108 c19108.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19108 : StrictCut c19108 := physical c19108 f19108 t19108 check19108
theorem check19634 : FifthStrict.CornerKernel.rawCheck f19634 t19634 c19634.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19634 : StrictCut c19634 := physical c19634 f19634 t19634 check19634
theorem check19636 : FifthStrict.CornerKernel.rawCheck f19636 t19636 c19636.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19636 : StrictCut c19636 := physical c19636 f19636 t19636 check19636
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15831
  · exact area16049
  · exact area16264
  · exact area18626
  · exact area18627
  · exact area19108
  · exact area19634
  · exact area19636
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0990
