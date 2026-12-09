import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0726
def c32881 : Cut := ⟨32881,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-5439393586742557),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f32881 : AnnotatedLeaf := [⟨⟨12948643003376473,[2, 10, 1, 11, 8, 5, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16425718360648368,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2004769087500661,[0, 9, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40678463586402431,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 3 true) .terminal .terminal))⟩]
def t32881 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (1,1) (.branch (1,0) .done .done) .done) .done))
def c32912 : Cut := ⟨32912,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-9518938776799475,-8159090380113836),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(0,1076360310941548)]⟩
def f32912 : AnnotatedLeaf := [⟨⟨5837136523689495,[0, 2, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28210263970965759,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16234984807768719,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21775208735503961,[0, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t32912 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
def c33021 : Cut := ⟨33021,[(63668139768255964,66026219018932111),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33021 : AnnotatedLeaf := [⟨⟨18281798980752369,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12731344609586223,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨8832663872478114,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32211786575111228,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33021 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (2,0) .done .done))))
def c33062 : Cut := ⟨33062,[(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33062 : AnnotatedLeaf := [⟨⟨27466744215916193,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15765031936632208,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13902635180180407,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14923182705199126,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33062 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done) .done)
def c33090 : Cut := ⟨33090,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-4843621399236970,-4305441243766195),(-679924198342820,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33090 : AnnotatedLeaf := [⟨⟨17701270739081964,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16913240819444622,[0, 9, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18918194808736539,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18524887670664810,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t33090 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (1,1) (.branch (0,3) .done .done) .done) .done))
def c33200 : Cut := ⟨33200,[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(0,14148475504056880),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33200 : AnnotatedLeaf := [⟨⟨937943868809832,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨33624285656725041,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36106217391274357,[0, 6, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1389147121118704,[0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33200 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done) .done)
def c33287 : Cut := ⟨33287,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f33287 : AnnotatedLeaf := [⟨⟨23345581333760339,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5914668759654912,[0, 6, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16263338806269313,[0, 9, 2, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨26534005138243370,[7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33287 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (2,3) .done (.branch (1,3) .done .done)) .done) .done)
def c33315 : Cut := ⟨33315,[(56593902016227524,61310060517579817),(325414936593308252,339563412097365133),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-3535368942042263,0),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f33315 : AnnotatedLeaf := [⟨⟨1272597783203987,[0, 2, 1, 9, 8, 10, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨29960048298611288,[2, 7, 12, 1, 10, 11, 0, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19284158592575163,[2, 12, 1, 5, 11, 0, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21540789363537496,[2, 7, 12, 1, 8, 4, 11, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t33315 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done (.branch (0,1) .done (.branch (2,1) .done .done))))
def cuts : List Cut := [c32881,c32912,c33021,c33062,c33090,c33200,c33287,c33315]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32881,t32881,c32881.box),(f32912,t32912,c32912.box),(f33021,t33021,c33021.box),(f33062,t33062,c33062.box),(f33090,t33090,c33090.box),(f33200,t33200,c33200.box),(f33287,t33287,c33287.box),(f33315,t33315,c33315.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32881 : FifthStrict.CornerKernel.rawCheck f32881 t32881 c32881.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32881 : StrictCut c32881 := physical c32881 f32881 t32881 check32881
theorem check32912 : FifthStrict.CornerKernel.rawCheck f32912 t32912 c32912.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32912 : StrictCut c32912 := physical c32912 f32912 t32912 check32912
theorem check33021 : FifthStrict.CornerKernel.rawCheck f33021 t33021 c33021.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33021 : StrictCut c33021 := physical c33021 f33021 t33021 check33021
theorem check33062 : FifthStrict.CornerKernel.rawCheck f33062 t33062 c33062.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33062 : StrictCut c33062 := physical c33062 f33062 t33062 check33062
theorem check33090 : FifthStrict.CornerKernel.rawCheck f33090 t33090 c33090.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33090 : StrictCut c33090 := physical c33090 f33090 t33090 check33090
theorem check33200 : FifthStrict.CornerKernel.rawCheck f33200 t33200 c33200.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33200 : StrictCut c33200 := physical c33200 f33200 t33200 check33200
theorem check33287 : FifthStrict.CornerKernel.rawCheck f33287 t33287 c33287.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33287 : StrictCut c33287 := physical c33287 f33287 t33287 check33287
theorem check33315 : FifthStrict.CornerKernel.rawCheck f33315 t33315 c33315.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33315 : StrictCut c33315 := physical c33315 f33315 t33315 check33315
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32881
  · exact area32912
  · exact area33021
  · exact area33062
  · exact area33090
  · exact area33200
  · exact area33287
  · exact area33315
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0726
