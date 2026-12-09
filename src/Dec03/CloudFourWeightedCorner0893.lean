import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0893
def c19274 : Cut := ⟨19274,[(58951981266903670,60131020892241743),(328952055469322472,336026293221350912),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-6799241983428197),(-3229080932824647,-1076360310941549),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f19274 : AnnotatedLeaf := [⟨⟨18289605286434479,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6524753681531413,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12370942584596164,[2, 7, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22317612475334078,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6974940490320177,[0, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨5579739519711622,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t19274 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)))
def c19287 : Cut := ⟨19287,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-1359848396685640,0),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-679924198342820,-339962099171410),(-1076360310941549,0)]⟩
def f19287 : AnnotatedLeaf := [⟨⟨10888163163506140,[2, 10, 1, 11, 8, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨26284154510173704,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5888487569609953,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9290832500508272,[0, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨9759853722776482,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9946102571353383,[0, 9, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩]
def t19287 : CornerProof.Search := (.branch (0,1) (.branch (2,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (2,1) .done .done))) .done) .done)
def c19960 : Cut := ⟨19960,[(61310060517579817,66026219018932111),(84890853024341283,88427971900355503),(3537118876014220,10611356628042660),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f19960 : AnnotatedLeaf := [⟨⟨1383193938878026,[0, 8, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨20552734676787971,[0, 8, 5, 1, 3, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5033969671362311,[0, 8, 2, 1, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32933569807545043,[0, 8, 2, 1, 3, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9089653309357058,[0, 9, 8, 5, 1, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨3064472633997524,[0, 8, 5, 11, 7]⟩,.terminal⟩]
def t19960 : CornerProof.Search := (.branch (0,3) (.branch (1,3) (.branch (0,0) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done) .done)
def c20291 : Cut := ⟨20291,[(0,2358079250676146),(113187804032455044,141484755040568805),(17685594380071100,21222713256085320),(17678029156913308,19037877553598947),(8610882487532388,10763603109415485),(13598483966856391,19037877553598947),(8610882487532388,15069044353181679),(1359848396685639,2719696793371278),(4305441243766194,6458161865649291)]⟩
def f20291 : AnnotatedLeaf := [⟨⟨5640713857573242,[0, 9, 3, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5463009166151794,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15467260126223558,[0, 9, 5, 11, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨169914256699631,[4, 0, 9, 5, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨15183027217158695,[0, 9, 2, 3, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨30133669414121013,[0, 9, 8, 3, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20291 : CornerProof.Search := (.branch (2,3) (.branch (1,2) (.branch (2,1) .done (.branch (2,0) (.branch (0,0) .done .done) .done)) .done) .done)
def c20323 : Cut := ⟨20323,[(56593902016227524,58951981266903670),(141484755040568805,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f20323 : AnnotatedLeaf := [⟨⟨1575808789040996,[11, 2, 1, 6, 10]⟩,.terminal⟩,⟨⟨7215993167413248,[0, 8, 12, 1, 6, 10]⟩,.terminal⟩,⟨⟨14717659026677831,[0, 8, 5, 12, 1, 6, 10]⟩,.terminal⟩,⟨⟨14225568853908755,[2, 1, 4, 0, 7]⟩,.terminal⟩,⟨⟨22591130037559919,[8, 5, 12, 1, 6, 10, 11]⟩,(.rotate 6 .terminal)⟩,⟨⟨11731434163327184,[0, 2, 12, 1, 6, 10]⟩,.terminal⟩]
def t20323 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) (.branch (0,1) .done (.branch (1,1) .done .done)) .done)))
def c20403 : Cut := ⟨20403,[(61310060517579817,66026219018932111),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-6458161865649292,-4305441243766195),(-2039772595028460,0),(-2152720621883098,0)]⟩
def f20403 : AnnotatedLeaf := [⟨⟨17900665036837933,[0, 9, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8636686023726994,[0, 2, 7, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2270817614191708,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23207367374405813,[0, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14874489425740026,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5167568563025459,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t20403 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,3) (.branch (1,1) .done .done) .done)) .done))
def c20655 : Cut := ⟨20655,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f20655 : AnnotatedLeaf := [⟨⟨14731738648207278,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨9274685330433094,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨746253736072289,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5860857373406486,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29410127799343914,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12033931150464872,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t20655 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (2,3) (.branch (2,1) .done .done) .done))))
def c20788 : Cut := ⟨20788,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f20788 : AnnotatedLeaf := [⟨⟨13435034573378655,[0, 9, 2, 7, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13581515700497152,[0, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨5342450470258066,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6394642015640947,[0, 2, 7, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6450065546440783,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨26853885731712331,[0, 2, 7, 1, 11, 8, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t20788 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,1) (.branch (1,3) .done (.branch (0,3) .done .done)) .done)) .done)
def cuts : List Cut := [c19274,c19287,c19960,c20291,c20323,c20403,c20655,c20788]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19274,t19274,c19274.box),(f19287,t19287,c19287.box),(f19960,t19960,c19960.box),(f20291,t20291,c20291.box),(f20323,t20323,c20323.box),(f20403,t20403,c20403.box),(f20655,t20655,c20655.box),(f20788,t20788,c20788.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19274 : FifthStrict.CornerKernel.rawCheck f19274 t19274 c19274.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19274 : StrictCut c19274 := physical c19274 f19274 t19274 check19274
theorem check19287 : FifthStrict.CornerKernel.rawCheck f19287 t19287 c19287.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19287 : StrictCut c19287 := physical c19287 f19287 t19287 check19287
theorem check19960 : FifthStrict.CornerKernel.rawCheck f19960 t19960 c19960.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19960 : StrictCut c19960 := physical c19960 f19960 t19960 check19960
theorem check20291 : FifthStrict.CornerKernel.rawCheck f20291 t20291 c20291.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20291 : StrictCut c20291 := physical c20291 f20291 t20291 check20291
theorem check20323 : FifthStrict.CornerKernel.rawCheck f20323 t20323 c20323.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20323 : StrictCut c20323 := physical c20323 f20323 t20323 check20323
theorem check20403 : FifthStrict.CornerKernel.rawCheck f20403 t20403 c20403.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20403 : StrictCut c20403 := physical c20403 f20403 t20403 check20403
theorem check20655 : FifthStrict.CornerKernel.rawCheck f20655 t20655 c20655.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20655 : StrictCut c20655 := physical c20655 f20655 t20655 check20655
theorem check20788 : FifthStrict.CornerKernel.rawCheck f20788 t20788 c20788.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20788 : StrictCut c20788 := physical c20788 f20788 t20788 check20788
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19274
  · exact area19287
  · exact area19960
  · exact area20291
  · exact area20323
  · exact area20403
  · exact area20655
  · exact area20788
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0893
