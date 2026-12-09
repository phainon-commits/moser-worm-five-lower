import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0208
def c26820 : Cut := ⟨26820,[(61310060517579817,63668139768255964),(334257733783343802,335142013502347357),(1768559438007110,7074237752028440),(2039772595028458,2379734694199868),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26820 : AnnotatedLeaf := [⟨⟨4160596328435516,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5968894621184244,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24621710443475343,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20124904478128337,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8615325198492796,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8566162968211697,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26820 : CornerProof.Search := (.branch (1,1) .done .done)
def c26908 : Cut := ⟨26908,[(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(-5381801554707744,-4843621399236970),(679924198342819,1359848396685639),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f26908 : AnnotatedLeaf := [⟨⟨267572616862542,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨19141183355636987,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨105978418200906,[0, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨31929556290699866,[0, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10854794804916650,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9758508551610982,[0, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t26908 : CornerProof.Search := (.branch (1,1) .done .done)
def c27040 : Cut := ⟨27040,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(0,14148475504056880),(-21757574346970227,-19037877553598949),(-7534522176590841,-6458161865649292),(-18357953355256130,-17678029156913310),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f27040 : AnnotatedLeaf := [⟨⟨12112409148189173,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21929449723149194,[4, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10211973476075125,[4, 9, 6, 2, 7, 1, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12110368116838049,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11380463312104243,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4312930261572150,[4, 0, 6, 2, 1, 12]⟩,(.cut 2 4 true (.side 2 true) .terminal .terminal)⟩]
def t27040 : CornerProof.Search := (.branch (0,0) .done .done)
def c27131 : Cut := ⟨27131,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8072702332061615,-7803612254326228),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f27131 : AnnotatedLeaf := [⟨⟨15434089565729703,[6, 2, 7, 1, 11, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3113891176205088,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7796409233111007,[6, 2, 7, 1, 11, 8, 12, 0]⟩,.terminal⟩,⟨⟨26581199403573699,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13401608424598746,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨5730396234709689,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t27131 : CornerProof.Search := (.branch (1,0) .done .done)
def c27219 : Cut := ⟨27219,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(-10878787173485114,-9518938776799475),(-9687242798473938,-8610882487532389),(-12918559768513574,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-1076360310941549)]⟩
def f27219 : AnnotatedLeaf := [⟨⟨15989004520955034,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9206364787337161,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨18866643129718947,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1866958362442372,[0, 6, 2, 1, 12]⟩,.terminal⟩,⟨⟨14542862651809348,[0, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11585760585665070,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27219 : CornerProof.Search := (.branch (0,0) .done .done)
def c27270 : Cut := ⟨27270,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,10611356628042660),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f27270 : AnnotatedLeaf := [⟨⟨2767893523949862,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23989866296451962,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15483818817218286,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19793805021670829,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6183355098690905,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3838855279946089,[0, 6, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t27270 : CornerProof.Search := (.branch (1,0) .done .done)
def c27385 : Cut := ⟨27385,[(66026219018932111,70742377520284405),(339563412097365133,346637649849393573),(0,7074237752028440),(5439393586742556,6119317785085375),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27385 : AnnotatedLeaf := [⟨⟨3176406834759327,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20250967241536026,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12785808562192065,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5404124210111282,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11020461061295425,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19419826128033809,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩]
def t27385 : CornerProof.Search := (.branch (2,1) .done .done)
def c27973 : Cut := ⟨27973,[(61310060517579817,62489100142917890),(332489174345336692,337794852659358022),(3537118876014220,5305678314021330),(-7479166181771017,-6799241983428197),(-1614540466412324,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-1076360310941549),(-3399620991714099,-2719696793371279),(-538180155470775,0)]⟩
def f27973 : AnnotatedLeaf := [⟨⟨18098256777620978,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨8599494009566969,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5437861215385607,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25503258750982970,[2, 7, 10, 1, 11, 8, 5, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7111471760875260,[5, 12, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7307251523496150,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t27973 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c26820,c26908,c27040,c27131,c27219,c27270,c27385,c27973]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26820,t26820,c26820.box),(f26908,t26908,c26908.box),(f27040,t27040,c27040.box),(f27131,t27131,c27131.box),(f27219,t27219,c27219.box),(f27270,t27270,c27270.box),(f27385,t27385,c27385.box),(f27973,t27973,c27973.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26820 : FifthStrict.CornerKernel.rawCheck f26820 t26820 c26820.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26820 : StrictCut c26820 := physical c26820 f26820 t26820 check26820
theorem check26908 : FifthStrict.CornerKernel.rawCheck f26908 t26908 c26908.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26908 : StrictCut c26908 := physical c26908 f26908 t26908 check26908
theorem check27040 : FifthStrict.CornerKernel.rawCheck f27040 t27040 c27040.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27040 : StrictCut c27040 := physical c27040 f27040 t27040 check27040
theorem check27131 : FifthStrict.CornerKernel.rawCheck f27131 t27131 c27131.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27131 : StrictCut c27131 := physical c27131 f27131 t27131 check27131
theorem check27219 : FifthStrict.CornerKernel.rawCheck f27219 t27219 c27219.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27219 : StrictCut c27219 := physical c27219 f27219 t27219 check27219
theorem check27270 : FifthStrict.CornerKernel.rawCheck f27270 t27270 c27270.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27270 : StrictCut c27270 := physical c27270 f27270 t27270 check27270
theorem check27385 : FifthStrict.CornerKernel.rawCheck f27385 t27385 c27385.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27385 : StrictCut c27385 := physical c27385 f27385 t27385 check27385
theorem check27973 : FifthStrict.CornerKernel.rawCheck f27973 t27973 c27973.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27973 : StrictCut c27973 := physical c27973 f27973 t27973 check27973
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26820
  · exact area26908
  · exact area27040
  · exact area27131
  · exact area27219
  · exact area27270
  · exact area27385
  · exact area27973
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0208
