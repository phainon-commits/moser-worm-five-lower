import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0846
def c26647 : Cut := ⟨26647,[(61310060517579817,66026219018932111),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-4843621399236970,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f26647 : AnnotatedLeaf := [⟨⟨20478631244092853,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨7228653398455335,[0, 6, 2, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨19412720509265902,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨24937588886113843,[2, 7, 10, 1, 8, 4, 0, 6]⟩,(.rotate 6 .terminal)⟩]
def t26647 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (2,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)) .done)
def c26698 : Cut := ⟨26698,[(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f26698 : AnnotatedLeaf := [⟨⟨29094831221777270,[5, 0, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16099379100910600,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2491480521162777,[9, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24371903194077287,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t26698 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done))
def c26816 : Cut := ⟨26816,[(61310060517579817,62489100142917890),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,5439393586742556),(-2152720621883098,0)]⟩
def f26816 : AnnotatedLeaf := [⟨⟨16753865816897059,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3217881666283795,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨32730996311241423,[0, 9, 7, 10, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19354850243505658,[0, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t26816 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (0,0) (.branch (2,1) .done .done) .done)) .done))
def c27122 : Cut := ⟨27122,[(74279496396298625,75458536021636699),(350174768725407793,351059048444411348),(3537118876014220,14148475504056880),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f27122 : AnnotatedLeaf := [⟨⟨2834708639791155,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3231580754877009,[6, 2, 10, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9092626270661529,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨56898678372598242,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t27122 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (0,3) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done) .done)
def c27179 : Cut := ⟨27179,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-6996342021120067,-6458161865649292),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f27179 : AnnotatedLeaf := [⟨⟨328184294433109,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨47837103808877883,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨5475236186938526,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨18417069747678416,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩]
def t27179 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (0,0) .done .done)))) .done)
def c27181 : Cut := ⟨27181,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-6996342021120067,-6458161865649292),(-14958332363542032,-13598483966856393),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f27181 : AnnotatedLeaf := [⟨⟨25476465164524153,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5411263449540390,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6286439029110462,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨34883426394752929,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27181 : CornerProof.Search := (.branch (1,0) .done (.branch (2,3) (.branch (1,1) (.branch (0,0) (.branch (0,1) .done .done) .done) .done) .done))
def c27221 : Cut := ⟨27221,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f27221 : AnnotatedLeaf := [⟨⟨11400058582169323,[0, 9, 6, 2, 1, 11]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15809417901350097,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32018120982495191,[0, 9, 6, 2, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12829996571913323,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t27221 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) (.branch (0,1) .done (.branch (2,3) .done .done)) .done) .done))
def c27222 : Cut := ⟨27222,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f27222 : AnnotatedLeaf := [⟨⟨25350182310894110,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8798231871743030,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28285024777433756,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9624155077857038,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t27222 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)) .done)
def cuts : List Cut := [c26647,c26698,c26816,c27122,c27179,c27181,c27221,c27222]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26647,t26647,c26647.box),(f26698,t26698,c26698.box),(f26816,t26816,c26816.box),(f27122,t27122,c27122.box),(f27179,t27179,c27179.box),(f27181,t27181,c27181.box),(f27221,t27221,c27221.box),(f27222,t27222,c27222.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26647 : FifthStrict.CornerKernel.rawCheck f26647 t26647 c26647.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26647 : StrictCut c26647 := physical c26647 f26647 t26647 check26647
theorem check26698 : FifthStrict.CornerKernel.rawCheck f26698 t26698 c26698.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26698 : StrictCut c26698 := physical c26698 f26698 t26698 check26698
theorem check26816 : FifthStrict.CornerKernel.rawCheck f26816 t26816 c26816.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26816 : StrictCut c26816 := physical c26816 f26816 t26816 check26816
theorem check27122 : FifthStrict.CornerKernel.rawCheck f27122 t27122 c27122.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27122 : StrictCut c27122 := physical c27122 f27122 t27122 check27122
theorem check27179 : FifthStrict.CornerKernel.rawCheck f27179 t27179 c27179.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27179 : StrictCut c27179 := physical c27179 f27179 t27179 check27179
theorem check27181 : FifthStrict.CornerKernel.rawCheck f27181 t27181 c27181.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27181 : StrictCut c27181 := physical c27181 f27181 t27181 check27181
theorem check27221 : FifthStrict.CornerKernel.rawCheck f27221 t27221 c27221.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27221 : StrictCut c27221 := physical c27221 f27221 t27221 check27221
theorem check27222 : FifthStrict.CornerKernel.rawCheck f27222 t27222 c27222.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27222 : StrictCut c27222 := physical c27222 f27222 t27222 check27222
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26647
  · exact area26698
  · exact area26816
  · exact area27122
  · exact area27179
  · exact area27181
  · exact area27221
  · exact area27222
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0846
