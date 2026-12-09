import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0929
def c32642 : Cut := ⟨32642,[(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(4079545190056917,5439393586742556),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,2719696793371278),(0,4305441243766194)]⟩
def f32642 : AnnotatedLeaf := [⟨⟨22218991619569990,[0, 9, 2, 3, 10, 1, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩,⟨⟨13552863943783009,[0, 9, 2, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 3 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨36285738474574936,[0, 9, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 5 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t32642 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (2,3) (.branch (1,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done) .done)))
def c32817 : Cut := ⟨32817,[(60131020892241743,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(-2039772595028460,-1359848396685640),(-2690900777353873,-2152720621883098),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-1359848396685640,-679924198342820),(-538180155470775,0)]⟩
def f32817 : AnnotatedLeaf := [⟨⟨22739748199484547,[2, 10, 1, 11, 5, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25163928515507149,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24153917322936238,[0, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32817 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (2,1) (.branch (0,0) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done) .done))
def c33194 : Cut := ⟨33194,[(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12918559768513571,13258521867684981),(-6458161865649292,-5919981710178518),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f33194 : AnnotatedLeaf := [⟨⟨14277230113608683,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2721822780625773,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨55058541143693479,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩]
def t33194 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,3) .done (.branch (0,3) (.branch (0,0) (.branch (1,1) .done .done) .done) .done)) .done))
def c33744 : Cut := ⟨33744,[(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(0,1359848396685639),(-7534522176590841,-6996342021120067),(-4079545190056918,-1359848396685640),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f33744 : AnnotatedLeaf := [⟨⟨18778865739196081,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15251359577700050,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38027368721031803,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t33744 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (1,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done)) .done)))
def c33882 : Cut := ⟨33882,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33882 : AnnotatedLeaf := [⟨⟨13275245273332480,[0, 2, 10, 3, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4260115287734080,[0, 9, 2, 7, 10, 3, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 3 true) .terminal .terminal))⟩,⟨⟨54522233476861374,[0, 9, 6, 2, 7, 10, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t33882 : CornerProof.Search := (.branch (0,1) (.branch (0,0) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) .done (.branch (1,1) .done .done)))) .done) .done)
def c34076 : Cut := ⟨34076,[(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]⟩
def f34076 : AnnotatedLeaf := [⟨⟨28113868752216069,[10, 0, 6, 2, 1, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27368662373273121,[2, 7, 12, 1, 10, 0, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16575062912438745,[2, 7, 1, 8, 10, 11, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t34076 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (2,0) (.branch (0,1) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done) .done) .done)
def c34104 : Cut := ⟨34104,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(222838489188895868,224607048626902978),(10878787173485113,16318180760227669),(-12847484229410389,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-3229080932824647)]⟩
def f34104 : AnnotatedLeaf := [⟨⟨24928398732627840,[0, 6, 2, 7, 12, 9, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩,⟨⟨16080044679335937,[0, 6, 2, 7, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31049150625964158,[0, 11, 2, 7, 1, 5, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t34104 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (0,1) .done .done)))) .done))
def c34494 : Cut := ⟨34494,[(0,4716158501352293),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(12916323731298582,16186489021939894),(-5439393586742557,0),(0,4305441243766194)]⟩
def f34494 : AnnotatedLeaf := [⟨⟨32076282773926063,[5, 0, 2, 3, 10, 1, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨39246112027546130,[5, 0, 2, 3, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨735199236455742,[0, 2, 7, 3, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t34494 : CornerProof.Search := (.branch (1,1) (.branch (2,0) (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done)) .done) .done)
def cuts : List Cut := [c32642,c32817,c33194,c33744,c33882,c34076,c34104,c34494]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32642,t32642,c32642.box),(f32817,t32817,c32817.box),(f33194,t33194,c33194.box),(f33744,t33744,c33744.box),(f33882,t33882,c33882.box),(f34076,t34076,c34076.box),(f34104,t34104,c34104.box),(f34494,t34494,c34494.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32642 : FifthStrict.CornerKernel.rawCheck f32642 t32642 c32642.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32642 : StrictCut c32642 := physical c32642 f32642 t32642 check32642
theorem check32817 : FifthStrict.CornerKernel.rawCheck f32817 t32817 c32817.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32817 : StrictCut c32817 := physical c32817 f32817 t32817 check32817
theorem check33194 : FifthStrict.CornerKernel.rawCheck f33194 t33194 c33194.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33194 : StrictCut c33194 := physical c33194 f33194 t33194 check33194
theorem check33744 : FifthStrict.CornerKernel.rawCheck f33744 t33744 c33744.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33744 : StrictCut c33744 := physical c33744 f33744 t33744 check33744
theorem check33882 : FifthStrict.CornerKernel.rawCheck f33882 t33882 c33882.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33882 : StrictCut c33882 := physical c33882 f33882 t33882 check33882
theorem check34076 : FifthStrict.CornerKernel.rawCheck f34076 t34076 c34076.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34076 : StrictCut c34076 := physical c34076 f34076 t34076 check34076
theorem check34104 : FifthStrict.CornerKernel.rawCheck f34104 t34104 c34104.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34104 : StrictCut c34104 := physical c34104 f34104 t34104 check34104
theorem check34494 : FifthStrict.CornerKernel.rawCheck f34494 t34494 c34494.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34494 : StrictCut c34494 := physical c34494 f34494 t34494 check34494
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32642
  · exact area32817
  · exact area33194
  · exact area33744
  · exact area33882
  · exact area34076
  · exact area34104
  · exact area34494
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0929
