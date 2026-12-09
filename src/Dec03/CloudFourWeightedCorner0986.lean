import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0986
def c32611 : Cut := ⟨32611,[(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(10878787173485113,13598483966856391),(-5869887270803350,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4488675779069300),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f32611 : AnnotatedLeaf := [⟨⟨20644721857267177,[0, 9, 2, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨17207248413492332,[2, 10, 1, 11, 6, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨34205623767168425,[0, 9, 7, 8, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t32611 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,0) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (0,2) (.branch (0,0) .done .done) .done))))) .done)
def c32956 : Cut := ⟨32956,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-6119317785085377,-5439393586742557),(0,1076360310941548)]⟩
def f32956 : AnnotatedLeaf := [⟨⟨30348793511719969,[9, 6, 2, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨3847339481335964,[9, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨37861461044872002,[9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t32956 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,1) .done (.branch (0,1) .done (.branch (1,3) .done .done))) .done))))
def c33001 : Cut := ⟨33001,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(5305678314021330,7074237752028440),(-679924198342820,0),(-6458161865649292,-5381801554707744),(-3399620991714099,-1359848396685640),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33001 : AnnotatedLeaf := [⟨⟨39227191000388463,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21067106447280596,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨11763296590258875,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33001 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) (.branch (0,3) .done (.branch (2,0) (.branch (0,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done)) .done))
def c33223 : Cut := ⟨33223,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-7534522176590841,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33223 : AnnotatedLeaf := [⟨⟨43213569043188437,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9242082520964746,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19601942473774751,[0, 9, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t33223 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (0,0) (.branch (1,0) .done (.branch (2,3) .done .done)) .done) .done))))
def c33232 : Cut := ⟨33232,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2690900777353873)]⟩
def f33232 : AnnotatedLeaf := [⟨⟨27002952285304909,[0, 9, 6, 7, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6422121035012122,[0, 9, 6, 7, 10, 3, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨38632520717610903,[0, 9, 2, 10, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t33232 : CornerProof.Search := (.branch (1,0) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (0,0) (.branch (1,1) .done .done) .done))))))
def c33447 : Cut := ⟨33447,[(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-3059658892542689,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f33447 : AnnotatedLeaf := [⟨⟨59040067361358122,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1431679910022273,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11585846766547540,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t33447 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (2,3) (.branch (0,0) (.branch (1,0) .done .done) .done) .done)))))
def c33837 : Cut := ⟨33837,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-8610882487532389,-7534522176590841),(-2719696793371279,-2039772595028460),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-3229080932824647,0)]⟩
def f33837 : AnnotatedLeaf := [⟨⟨17067262036290007,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4565868557546341,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨50424463444091587,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩]
def t33837 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (0,0) .done .done))))) .done))
def c33978 : Cut := ⟨33978,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(9518938776799473,10878787173485113),(-12503483437201142,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,6799241983428195),(-4843621399236970,-4305441243766195)]⟩
def f33978 : AnnotatedLeaf := [⟨⟨22883113749669878,[0, 9, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨29713171487447567,[0, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19461308800810489,[0, 6, 2, 7, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33978 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,0) (.branch (2,1) .done (.branch (1,0) (.branch (1,3) .done .done) .done)) .done) .done)))
def cuts : List Cut := [c32611,c32956,c33001,c33223,c33232,c33447,c33837,c33978]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32611,t32611,c32611.box),(f32956,t32956,c32956.box),(f33001,t33001,c33001.box),(f33223,t33223,c33223.box),(f33232,t33232,c33232.box),(f33447,t33447,c33447.box),(f33837,t33837,c33837.box),(f33978,t33978,c33978.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32611 : FifthStrict.CornerKernel.rawCheck f32611 t32611 c32611.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32611 : StrictCut c32611 := physical c32611 f32611 t32611 check32611
theorem check32956 : FifthStrict.CornerKernel.rawCheck f32956 t32956 c32956.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32956 : StrictCut c32956 := physical c32956 f32956 t32956 check32956
theorem check33001 : FifthStrict.CornerKernel.rawCheck f33001 t33001 c33001.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33001 : StrictCut c33001 := physical c33001 f33001 t33001 check33001
theorem check33223 : FifthStrict.CornerKernel.rawCheck f33223 t33223 c33223.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33223 : StrictCut c33223 := physical c33223 f33223 t33223 check33223
theorem check33232 : FifthStrict.CornerKernel.rawCheck f33232 t33232 c33232.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33232 : StrictCut c33232 := physical c33232 f33232 t33232 check33232
theorem check33447 : FifthStrict.CornerKernel.rawCheck f33447 t33447 c33447.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33447 : StrictCut c33447 := physical c33447 f33447 t33447 check33447
theorem check33837 : FifthStrict.CornerKernel.rawCheck f33837 t33837 c33837.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33837 : StrictCut c33837 := physical c33837 f33837 t33837 check33837
theorem check33978 : FifthStrict.CornerKernel.rawCheck f33978 t33978 c33978.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33978 : StrictCut c33978 := physical c33978 f33978 t33978 check33978
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32611
  · exact area32956
  · exact area33001
  · exact area33223
  · exact area33232
  · exact area33447
  · exact area33837
  · exact area33978
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0986
