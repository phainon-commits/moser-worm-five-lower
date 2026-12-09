import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0591
def c28275 : Cut := ⟨28275,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-5919981710178518,-5381801554707744),(679924198342819,1359848396685639),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28275 : AnnotatedLeaf := [⟨⟨3254562083343525,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10089832179243542,[0, 9, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19684655132583531,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22122074587934541,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16906470054822795,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28275 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)
def c28308 : Cut := ⟨28308,[(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5381801554707744,-4843621399236970),(339962099171409,679924198342819),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,-137431125652897)]⟩
def f28308 : AnnotatedLeaf := [⟨⟨25698048488620334,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12548717447743262,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12372034460947678,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3605274896322217,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17833518744294442,[0, 9, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t28308 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c28497 : Cut := ⟨28497,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-7534522176590841),(-14958332363542032,-14278408165199213),(-10763603109415486,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f28497 : AnnotatedLeaf := [⟨⟨9933833665236848,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10784931775392878,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨9285767193363841,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨31266439013273553,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10786622390660815,[0, 9, 6, 2, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t28497 : CornerProof.Search := (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) .done .done)))
def c28555 : Cut := ⟨28555,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-12918559768513574,-12238635570170754),(-8610882487532389,-7534522176590841),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-513501150088724)]⟩
def f28555 : AnnotatedLeaf := [⟨⟨40423584162536461,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨5413278540155646,[12, 0, 9, 6, 2, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨13437278937822875,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10879382142159702,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1904070255253250,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t28555 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (0,3) .done .done)))
def c28657 : Cut := ⟨28657,[(14148475504056880,16506554754733027),(438602740625763297,445676978377791737),(0,14148475504056880),(-23117422743655867,-21757574346970227),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(9222931044379263,12916323731298582),(-8159090380113836,-2719696793371279),(0,4305441243766194)]⟩
def f28657 : AnnotatedLeaf := [⟨⟨13323148729503331,[2, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3556604315005239,[8, 12, 2, 1, 11, 7]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨34679553302364093,[2, 6, 10, 1, 11, 7, 8, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10488091979475378,[2, 6, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10010195711579893,[9, 6, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t28657 : CornerProof.Search := (.branch (1,0) (.branch (2,0) (.branch (1,1) .done .done) .done) .done)
def c28786 : Cut := ⟨28786,[(66026219018932111,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(5439393586742556,6119317785085375),(-8610882487532389,-6458161865649292),(-339962099171410,0),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28786 : AnnotatedLeaf := [⟨⟨17213215214630203,[0, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10033676625379550,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4615228302307926,[0, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22221557973003208,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨17973915922607045,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t28786 : CornerProof.Search := (.branch (2,1) (.branch (0,0) (.branch (0,3) .done .done) .done) .done)
def c28805 : Cut := ⟨28805,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,10611356628042660),(3399620991714097,4079545190056917),(-8610882487532389,-7534522176590841),(-2039772595028460,-1359848396685640),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f28805 : AnnotatedLeaf := [⟨⟨36055302756412473,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨77490736628387,[6, 2, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨11807622603058525,[0, 9, 6, 2, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2786234343360336,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21330943598468212,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t28805 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done))
def c28859 : Cut := ⟨28859,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10198862975142293,10878787173485113),(-11301783264886261,-10763603109415486),(4079545190056917,4759469388399736),(-4305441243766195,-2152720621883098)]⟩
def f28859 : AnnotatedLeaf := [⟨⟨1121569173383350,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22522516292113846,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨6643844269479460,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8179275729816491,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨33590388573134787,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩]
def t28859 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (1,3) .done .done) .done))
def cuts : List Cut := [c28275,c28308,c28497,c28555,c28657,c28786,c28805,c28859]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28275,t28275,c28275.box),(f28308,t28308,c28308.box),(f28497,t28497,c28497.box),(f28555,t28555,c28555.box),(f28657,t28657,c28657.box),(f28786,t28786,c28786.box),(f28805,t28805,c28805.box),(f28859,t28859,c28859.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28275 : FifthStrict.CornerKernel.rawCheck f28275 t28275 c28275.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28275 : StrictCut c28275 := physical c28275 f28275 t28275 check28275
theorem check28308 : FifthStrict.CornerKernel.rawCheck f28308 t28308 c28308.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28308 : StrictCut c28308 := physical c28308 f28308 t28308 check28308
theorem check28497 : FifthStrict.CornerKernel.rawCheck f28497 t28497 c28497.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28497 : StrictCut c28497 := physical c28497 f28497 t28497 check28497
theorem check28555 : FifthStrict.CornerKernel.rawCheck f28555 t28555 c28555.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28555 : StrictCut c28555 := physical c28555 f28555 t28555 check28555
theorem check28657 : FifthStrict.CornerKernel.rawCheck f28657 t28657 c28657.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28657 : StrictCut c28657 := physical c28657 f28657 t28657 check28657
theorem check28786 : FifthStrict.CornerKernel.rawCheck f28786 t28786 c28786.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28786 : StrictCut c28786 := physical c28786 f28786 t28786 check28786
theorem check28805 : FifthStrict.CornerKernel.rawCheck f28805 t28805 c28805.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28805 : StrictCut c28805 := physical c28805 f28805 t28805 check28805
theorem check28859 : FifthStrict.CornerKernel.rawCheck f28859 t28859 c28859.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28859 : StrictCut c28859 := physical c28859 f28859 t28859 check28859
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28275
  · exact area28308
  · exact area28497
  · exact area28555
  · exact area28657
  · exact area28786
  · exact area28805
  · exact area28859
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0591
