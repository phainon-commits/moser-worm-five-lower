import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0405
def c32928 : Cut := ⟨32928,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-741668639306061),(-2719696793371279,-2039772595028460),(0,1076360310941548)]⟩
def f32928 : AnnotatedLeaf := [⟨⟨21182252104652602,[2, 7, 1, 11, 3, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9017779255100798,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12943672758770113,[2, 7, 10, 1, 11, 8, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11955222856670025,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16958667062734395,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32928 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c33282 : Cut := ⟨33282,[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(1359848396685639,4079545190056917),(-2152720621883098,0)]⟩
def f33282 : AnnotatedLeaf := [⟨⟨14677768374963999,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 4 10 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7179166764885878,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8034643456445819,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33377018687313890,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8788996754318347,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩]
def t33282 : CornerProof.Search := (.branch (0,3) (.branch (0,1) .done .done) .done)
def c33330 : Cut := ⟨33330,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33330 : AnnotatedLeaf := [⟨⟨1502822804961483,[0, 9, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32250989292974780,[0, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20700675278968847,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2830816088561226,[0, 9, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14772290572461597,[0, 9, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t33330 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def c33360 : Cut := ⟨33360,[(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-16318180760227671,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]⟩
def f33360 : AnnotatedLeaf := [⟨⟨1291895672870368,[0, 6, 2, 7, 12, 1, 3, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9918092137144269,[0, 2, 7, 1, 5, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6908197720236555,[0, 2, 7, 1, 8, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15548112509277116,[0, 6, 2, 12, 1, 8, 5, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38391295998399625,[0, 6, 2, 7, 12, 1, 3, 10, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33360 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done .done))
def c33409 : Cut := ⟨33409,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f33409 : AnnotatedLeaf := [⟨⟨9354030541301642,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11805961459343168,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27918326563678502,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13194554242780086,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9784721230824535,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33409 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) .done .done))
def c33588 : Cut := ⟨33588,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-1359848396685640,-679924198342820),(-3229080932824647,-1076360310941549)]⟩
def f33588 : AnnotatedLeaf := [⟨⟨2627761751730017,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7593532806479478,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29546407660816868,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14147176820894141,[6, 2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨18142714998007430,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33588 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) .done .done))
def c33596 : Cut := ⟨33596,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8485903634705186,-6458161865649292),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]⟩
def f33596 : AnnotatedLeaf := [⟨⟨4451872718750526,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨5330651105961298,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20890973383151736,[2, 7, 1, 3, 5, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨33526901547862423,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7857195282201951,[2, 7, 10, 1, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t33596 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done .done) .done)
def c33931 : Cut := ⟨33931,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-2152720621883098,0)]⟩
def f33931 : AnnotatedLeaf := [⟨⟨3307324962848430,[0, 6, 2, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨7035596483371733,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18050413705666088,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨33770300566547105,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨9893958319494577,[0, 9, 6, 2, 7, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t33931 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c32928,c33282,c33330,c33360,c33409,c33588,c33596,c33931]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32928,t32928,c32928.box),(f33282,t33282,c33282.box),(f33330,t33330,c33330.box),(f33360,t33360,c33360.box),(f33409,t33409,c33409.box),(f33588,t33588,c33588.box),(f33596,t33596,c33596.box),(f33931,t33931,c33931.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32928 : FifthStrict.CornerKernel.rawCheck f32928 t32928 c32928.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32928 : StrictCut c32928 := physical c32928 f32928 t32928 check32928
theorem check33282 : FifthStrict.CornerKernel.rawCheck f33282 t33282 c33282.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33282 : StrictCut c33282 := physical c33282 f33282 t33282 check33282
theorem check33330 : FifthStrict.CornerKernel.rawCheck f33330 t33330 c33330.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33330 : StrictCut c33330 := physical c33330 f33330 t33330 check33330
theorem check33360 : FifthStrict.CornerKernel.rawCheck f33360 t33360 c33360.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33360 : StrictCut c33360 := physical c33360 f33360 t33360 check33360
theorem check33409 : FifthStrict.CornerKernel.rawCheck f33409 t33409 c33409.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33409 : StrictCut c33409 := physical c33409 f33409 t33409 check33409
theorem check33588 : FifthStrict.CornerKernel.rawCheck f33588 t33588 c33588.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33588 : StrictCut c33588 := physical c33588 f33588 t33588 check33588
theorem check33596 : FifthStrict.CornerKernel.rawCheck f33596 t33596 c33596.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33596 : StrictCut c33596 := physical c33596 f33596 t33596 check33596
theorem check33931 : FifthStrict.CornerKernel.rawCheck f33931 t33931 c33931.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33931 : StrictCut c33931 := physical c33931 f33931 t33931 check33931
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32928
  · exact area33282
  · exact area33330
  · exact area33360
  · exact area33409
  · exact area33588
  · exact area33596
  · exact area33931
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0405
