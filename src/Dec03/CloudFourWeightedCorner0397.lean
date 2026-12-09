import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0397
def c27999 : Cut := ⟨27999,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-6458161865649292,-2152720621883098),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f27999 : AnnotatedLeaf := [⟨⟨23036322461998133,[2, 7, 10, 1, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨12748259553325874,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18842827518428660,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9259338071709332,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8170846432465934,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27999 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done .done))
def c28002 : Cut := ⟨28002,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4759469388399738),(-2690900777353873,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f28002 : AnnotatedLeaf := [⟨⟨13343529413999895,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21861468837690087,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4186298547466606,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24929918618528963,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7736378620242383,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t28002 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c28102 : Cut := ⟨28102,[(9432317002704587,18864634005409174),(258209677949038070,261746796825052290),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,4843621399236968),(-2039772595028460,-1359848396685640),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f28102 : AnnotatedLeaf := [⟨⟨20177837049959876,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5634164903139105,[0, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10212357831281724,[0, 2, 10, 1, 5, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23052293595371075,[0, 7, 10, 1, 11, 4, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12980940658176154,[0, 7, 3, 1, 5, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t28102 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done .done))
def c28111 : Cut := ⟨28111,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(0,679924198342819),(-3767261088295421,-3229080932824647),(-4759469388399738,-2039772595028460),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,-538180155470775)]⟩
def f28111 : AnnotatedLeaf := [⟨⟨10175857201136999,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11779962719126314,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10495676473593434,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22809671064559353,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16796426579511833,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28111 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done .done))
def c28162 : Cut := ⟨28162,[(62489100142917890,63668139768255964),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f28162 : AnnotatedLeaf := [⟨⟨7211348760035778,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨110451321182765,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9743926174504006,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34067324711579986,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20924543070625398,[0, 9, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28162 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c28518 : Cut := ⟨28518,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f28518 : AnnotatedLeaf := [⟨⟨6856065694510514,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23868506440359213,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26081194470651896,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1555003598359421,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨13696823834046889,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t28518 : CornerProof.Search := (.branch (1,1) .done (.branch (1,3) .done .done))
def c28626 : Cut := ⟨28626,[(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f28626 : AnnotatedLeaf := [⟨⟨4150368477688141,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9512859755477715,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28737663374147136,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨22736743541925349,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨6919958888689593,[2, 7, 1, 11, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t28626 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def c28633 : Cut := ⟨28633,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,10611356628042660),(-4079545190056918,-2719696793371279),(-8610882487532389,-8072702332061615),(-7479166181771017,-6799241983428197),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-67500671790969)]⟩
def f28633 : AnnotatedLeaf := [⟨⟨25015071840522075,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7149839540285223,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨12591433549776916,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23406863579301023,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨3894385528042696,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t28633 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c27999,c28002,c28102,c28111,c28162,c28518,c28626,c28633]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27999,t27999,c27999.box),(f28002,t28002,c28002.box),(f28102,t28102,c28102.box),(f28111,t28111,c28111.box),(f28162,t28162,c28162.box),(f28518,t28518,c28518.box),(f28626,t28626,c28626.box),(f28633,t28633,c28633.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27999 : FifthStrict.CornerKernel.rawCheck f27999 t27999 c27999.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27999 : StrictCut c27999 := physical c27999 f27999 t27999 check27999
theorem check28002 : FifthStrict.CornerKernel.rawCheck f28002 t28002 c28002.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28002 : StrictCut c28002 := physical c28002 f28002 t28002 check28002
theorem check28102 : FifthStrict.CornerKernel.rawCheck f28102 t28102 c28102.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28102 : StrictCut c28102 := physical c28102 f28102 t28102 check28102
theorem check28111 : FifthStrict.CornerKernel.rawCheck f28111 t28111 c28111.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28111 : StrictCut c28111 := physical c28111 f28111 t28111 check28111
theorem check28162 : FifthStrict.CornerKernel.rawCheck f28162 t28162 c28162.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28162 : StrictCut c28162 := physical c28162 f28162 t28162 check28162
theorem check28518 : FifthStrict.CornerKernel.rawCheck f28518 t28518 c28518.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28518 : StrictCut c28518 := physical c28518 f28518 t28518 check28518
theorem check28626 : FifthStrict.CornerKernel.rawCheck f28626 t28626 c28626.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28626 : StrictCut c28626 := physical c28626 f28626 t28626 check28626
theorem check28633 : FifthStrict.CornerKernel.rawCheck f28633 t28633 c28633.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28633 : StrictCut c28633 := physical c28633 f28633 t28633 check28633
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27999
  · exact area28002
  · exact area28102
  · exact area28111
  · exact area28162
  · exact area28518
  · exact area28626
  · exact area28633
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0397
