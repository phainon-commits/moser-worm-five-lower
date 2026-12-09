import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0769
def c16653 : Cut := ⟨16653,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(8159090380113834,8839014578456653),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16653 : AnnotatedLeaf := [⟨⟨185742427620260,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22972067817731316,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13176378638256363,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3024382238673109,[0, 9, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨25639752644424799,[0, 9, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7059270271222087,[0, 9, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t16653 : CornerProof.Search := (.branch (0,1) (.branch (1,3) .done (.branch (1,0) (.branch (2,1) .done .done) .done)) .done)
def c16808 : Cut := ⟨16808,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-6458161865649292,-5381801554707744),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f16808 : AnnotatedLeaf := [⟨⟨8454088558066865,[2, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13575714645407249,[2, 1, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨5379923595071849,[2, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9740273882776799,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12082826059154916,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨22824767297450255,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16808 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)))
def c16875 : Cut := ⟨16875,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-5779355685913967,-5439393586742557),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f16875 : AnnotatedLeaf := [⟨⟨4984418407164971,[6, 2, 7, 10, 1, 4, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16675425666163493,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨2984760148636637,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22799433986289573,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9697735969432928,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14915819860240331,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16875 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) (.branch (1,1) .done (.branch (2,3) .done .done)) .done))
def c16933 : Cut := ⟨16933,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,10611356628042660),(0,679924198342819),(-8610882487532389,-7534522176590841),(-4759469388399738,-4079545190056918),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f16933 : AnnotatedLeaf := [⟨⟨13125136118411768,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20062993530079671,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3835239501934860,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15689631374634079,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨435512351370346,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18909081161497209,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t16933 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))
def c17098 : Cut := ⟨17098,[(63668139768255964,66026219018932111),(90196531338362613,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f17098 : AnnotatedLeaf := [⟨⟨1949632634155472,[0, 9, 8, 5, 3, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨6638321271069235,[0, 9, 8, 5, 1, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29887881249088017,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9258771915192976,[5, 10, 3, 4, 12, 0, 8]⟩,(.rotate 6 .terminal)⟩,⟨⟨17539625578000072,[0, 9, 8, 5, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨6783361390422161,[0, 9, 2, 10, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t17098 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (1,0) .done (.branch (2,3) .done .done))) .done)
def c17176 : Cut := ⟨17176,[(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f17176 : AnnotatedLeaf := [⟨⟨6029384455392678,[4, 0, 2, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨19521129881980402,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5608559675051851,[4, 9, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11744941154901753,[2, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17081567935746301,[2, 1, 4, 7, 9]⟩,.terminal⟩,⟨⟨12072010934854948,[8, 1, 4, 7, 9]⟩,.terminal⟩]
def t17176 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) .done (.branch (0,3) (.branch (2,0) .done .done) .done)))
def c17387 : Cut := ⟨17387,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f17387 : AnnotatedLeaf := [⟨⟨11286693024313737,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9266615447094983,[0, 9, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨19916893279486365,[2, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7016874681409110,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10614443014451403,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13956074591172334,[2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t17387 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done)))
def c17388 : Cut := ⟨17388,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-1614540466412324,-1076360310941549),(-8159090380113836,-6799241983428197),(-2152720621883098,-81977763009129),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f17388 : AnnotatedLeaf := [⟨⟨11286693024313737,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9266615447094983,[0, 9, 6, 2, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨19916893279486365,[2, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7016874681409110,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10614443014451403,[0, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13956074591172334,[2, 10, 1, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t17388 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) (.branch (0,0) .done .done) .done)))
def cuts : List Cut := [c16653,c16808,c16875,c16933,c17098,c17176,c17387,c17388]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16653,t16653,c16653.box),(f16808,t16808,c16808.box),(f16875,t16875,c16875.box),(f16933,t16933,c16933.box),(f17098,t17098,c17098.box),(f17176,t17176,c17176.box),(f17387,t17387,c17387.box),(f17388,t17388,c17388.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16653 : FifthStrict.CornerKernel.rawCheck f16653 t16653 c16653.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16653 : StrictCut c16653 := physical c16653 f16653 t16653 check16653
theorem check16808 : FifthStrict.CornerKernel.rawCheck f16808 t16808 c16808.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16808 : StrictCut c16808 := physical c16808 f16808 t16808 check16808
theorem check16875 : FifthStrict.CornerKernel.rawCheck f16875 t16875 c16875.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16875 : StrictCut c16875 := physical c16875 f16875 t16875 check16875
theorem check16933 : FifthStrict.CornerKernel.rawCheck f16933 t16933 c16933.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16933 : StrictCut c16933 := physical c16933 f16933 t16933 check16933
theorem check17098 : FifthStrict.CornerKernel.rawCheck f17098 t17098 c17098.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17098 : StrictCut c17098 := physical c17098 f17098 t17098 check17098
theorem check17176 : FifthStrict.CornerKernel.rawCheck f17176 t17176 c17176.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17176 : StrictCut c17176 := physical c17176 f17176 t17176 check17176
theorem check17387 : FifthStrict.CornerKernel.rawCheck f17387 t17387 c17387.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17387 : StrictCut c17387 := physical c17387 f17387 t17387 check17387
theorem check17388 : FifthStrict.CornerKernel.rawCheck f17388 t17388 c17388.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17388 : StrictCut c17388 := physical c17388 f17388 t17388 check17388
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16653
  · exact area16808
  · exact area16875
  · exact area16933
  · exact area17098
  · exact area17176
  · exact area17387
  · exact area17388
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0769
