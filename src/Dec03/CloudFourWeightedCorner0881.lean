import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0881
def c32650 : Cut := ⟨32650,[(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(6996342021120065,7534522176590839),(9518938776799473,10878787173485113),(8610882487532388,9149062643003162),(0,5439393586742556),(0,2152720621883097)]⟩
def f32650 : AnnotatedLeaf := [⟨⟨1493151236182864,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨12821157856134601,[0, 8, 3, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨12524537814012433,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22084669801184498,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23134077330413538,[0, 2, 5, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t32650 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (1,3) (.branch (0,0) (.branch (2,1) .done .done) .done) .done) .done))
def c32769 : Cut := ⟨32769,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4759469388399738),(-2152720621883098,-1614540466412324),(-9518938776799475,-6799241983428197),(-3229080932824647,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f32769 : AnnotatedLeaf := [⟨⟨12357246453568491,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25547305324476986,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11987004807256180,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19251304023882468,[2, 7, 1, 11, 3, 4, 0, 9]⟩,(.rotate 6 .terminal)⟩,⟨⟨2914733428743808,[4, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t32769 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,0) .done (.branch (2,3) .done (.branch (0,0) .done .done))) .done))
def c32999 : Cut := ⟨32999,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,5439393586742556),(-2152720621883098,0)]⟩
def f32999 : AnnotatedLeaf := [⟨⟨11159695777506631,[2, 7, 10, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨14857534129747713,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21032783181454916,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7221108463956406,[2, 7, 10, 11, 5, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨17786472485262267,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t32999 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (0,0) .done (.branch (1,3) .done (.branch (0,1) .done .done)))))
def c33054 : Cut := ⟨33054,[(56593902016227524,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4574531321501583,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4574531321501583),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33054 : AnnotatedLeaf := [⟨⟨13476761959687752,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19498243558461048,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14334520642335522,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5470693238394118,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨19277374639049494,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t33054 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (1,3) (.branch (0,1) .done (.branch (0,3) .done .done)) .done) .done) .done)
def c33091 : Cut := ⟨33091,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,10611356628042660),(2719696793371278,4079545190056917),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33091 : AnnotatedLeaf := [⟨⟨9867596821587780,[0, 9, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16317863258150475,[0, 9, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2165119425808895,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10846743222627297,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32860271309753486,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t33091 : CornerProof.Search := (.branch (1,1) (.branch (2,3) (.branch (0,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)) .done) .done)
def c33108 : Cut := ⟨33108,[(63668139768255964,64847179393594037),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-1359848396685640,0),(-5381801554707744,-4843621399236970),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33108 : AnnotatedLeaf := [⟨⟨4740211176264745,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨116554959563089,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35979702018516296,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10909971228406588,[2, 10, 1, 4, 5, 12, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20311154655177215,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t33108 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,0) (.branch (1,3) .done (.branch (0,0) .done .done)) .done) .done))
def c33482 : Cut := ⟨33482,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-1076360310941549)]⟩
def f33482 : AnnotatedLeaf := [⟨⟨3307193457739180,[0, 9, 6, 2, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨21172680859724413,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10850731127751612,[0, 9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17980093059862124,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨18746895532850605,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33482 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (1,1) .done .done)))) .done)
def c33573 : Cut := ⟨33573,[(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-5381801554707744,-4305441243766195)]⟩
def f33573 : AnnotatedLeaf := [⟨⟨34908886611395370,[2, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4153081802241270,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13354767817939956,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5866804214584842,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13774053591766495,[9, 2, 1, 5, 0]⟩,.terminal⟩]
def t33573 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done (.branch (0,0) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)))
def cuts : List Cut := [c32650,c32769,c32999,c33054,c33091,c33108,c33482,c33573]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32650,t32650,c32650.box),(f32769,t32769,c32769.box),(f32999,t32999,c32999.box),(f33054,t33054,c33054.box),(f33091,t33091,c33091.box),(f33108,t33108,c33108.box),(f33482,t33482,c33482.box),(f33573,t33573,c33573.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32650 : FifthStrict.CornerKernel.rawCheck f32650 t32650 c32650.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32650 : StrictCut c32650 := physical c32650 f32650 t32650 check32650
theorem check32769 : FifthStrict.CornerKernel.rawCheck f32769 t32769 c32769.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32769 : StrictCut c32769 := physical c32769 f32769 t32769 check32769
theorem check32999 : FifthStrict.CornerKernel.rawCheck f32999 t32999 c32999.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32999 : StrictCut c32999 := physical c32999 f32999 t32999 check32999
theorem check33054 : FifthStrict.CornerKernel.rawCheck f33054 t33054 c33054.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33054 : StrictCut c33054 := physical c33054 f33054 t33054 check33054
theorem check33091 : FifthStrict.CornerKernel.rawCheck f33091 t33091 c33091.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33091 : StrictCut c33091 := physical c33091 f33091 t33091 check33091
theorem check33108 : FifthStrict.CornerKernel.rawCheck f33108 t33108 c33108.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33108 : StrictCut c33108 := physical c33108 f33108 t33108 check33108
theorem check33482 : FifthStrict.CornerKernel.rawCheck f33482 t33482 c33482.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33482 : StrictCut c33482 := physical c33482 f33482 t33482 check33482
theorem check33573 : FifthStrict.CornerKernel.rawCheck f33573 t33573 c33573.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33573 : StrictCut c33573 := physical c33573 f33573 t33573 check33573
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32650
  · exact area32769
  · exact area32999
  · exact area33054
  · exact area33091
  · exact area33108
  · exact area33482
  · exact area33573
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0881
