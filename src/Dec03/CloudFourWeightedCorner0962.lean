import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0962
def c6660 : Cut := ⟨6660,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6660 : AnnotatedLeaf := [⟨⟨12342462600815265,[7, 10, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2601779584759791,[0, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18498749480478604,[0, 9, 7, 10, 3, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨13310838482195485,[0, 9, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15581739755253871,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9722024134424916,[7, 8, 11, 5, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t6660 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,0) (.branch (0,0) .done .done) (.branch (0,0) (.branch (2,0) .done .done) .done)) .done))
def c7127 : Cut := ⟨7127,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-9718482647793140),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7127 : AnnotatedLeaf := [⟨⟨507180473605318,[4, 0, 7, 2, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7787851377224835,[0, 8, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10273989762052284,[4, 9, 8, 1, 11]⟩,.terminal⟩,⟨⟨21152073282253534,[4, 9, 2, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨1196262849187705,[8, 10, 1, 4, 9]⟩,.terminal⟩,⟨⟨31140236293604257,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t7127 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (2,1) (.branch (2,3) .done (.branch (1,0) .done (.branch (0,1) .done .done))) .done) .done) .done)
def c7759 : Cut := ⟨7759,[(9432317002704587,18864634005409174),(137947636164554584,141484755040568805),(0,28296951008113761),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0)]⟩
def f7759 : AnnotatedLeaf := [⟨⟨11584229001503794,[2, 3, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11341860473711056,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16906187949342136,[8, 1, 4, 7, 0]⟩,.terminal⟩,⟨⟨8983187935025297,[2, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12998369949022048,[2, 5, 1, 4, 0]⟩,.terminal⟩,⟨⟨10243758729323602,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩]
def t7759 : CornerProof.Search := (.branch (0,0) (.branch (0,3) .done (.branch (1,1) .done (.branch (0,1) .done .done))) (.branch (0,3) .done (.branch (0,1) .done .done)))
def c8703 : Cut := ⟨8703,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f8703 : AnnotatedLeaf := [⟨⟨15429084733478204,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7229721796402136,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7133018775820980,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11841881665567917,[0, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21338657219794785,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9085229846863911,[0, 9, 7, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t8703 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done (.branch (2,1) .done (.branch (2,0) .done .done))))))
def c8704 : Cut := ⟨8704,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f8704 : AnnotatedLeaf := [⟨⟨2554489410771798,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3536315922943108,[0, 8, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨54650003192363260,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3641682067767474,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5340957941312758,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2334145502769535,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t8704 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,1) (.branch (1,0) .done .done) .done) (.branch (1,0) .done .done))))
def c8706 : Cut := ⟨8706,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f8706 : AnnotatedLeaf := [⟨⟨2554489410771798,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3536315922943108,[0, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨54650003192363260,[0, 9, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3641682067767474,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5340957941312758,[0, 9, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2334145502769535,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t8706 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) (.branch (1,1) (.branch (1,0) .done .done) .done) (.branch (1,0) .done .done))))
def c10405 : Cut := ⟨10405,[(70742377520284405,71921417145622478),(344205880622133796,344426950551884685),(1768559438007110,3537118876014220),(-10878787173485114,-10538825074313705),(-8072702332061615,-7534522176590841),(-11898673470999344,-11558711371827934),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10405 : AnnotatedLeaf := [⟨⟨8516618103589639,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5732408797578760,[0, 6, 2, 10, 1, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14403611985445787,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28693856046535446,[0, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2203545074539917,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12507554030238384,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t10405 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (2,1) .done (.branch (0,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done)) .done) .done)
def c10601 : Cut := ⟨10601,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10601 : AnnotatedLeaf := [⟨⟨29430076800138127,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨966517011626823,[0, 6, 2, 7, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25253195023104474,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4443413377835128,[0, 9, 6, 2, 7, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨9690477463870299,[0, 9, 6, 2, 7, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2273914361353082,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t10601 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,0) (.branch (1,1) (.branch (1,0) .done .done) .done) (.branch (1,0) .done .done))))
def cuts : List Cut := [c6660,c7127,c7759,c8703,c8704,c8706,c10405,c10601]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6660,t6660,c6660.box),(f7127,t7127,c7127.box),(f7759,t7759,c7759.box),(f8703,t8703,c8703.box),(f8704,t8704,c8704.box),(f8706,t8706,c8706.box),(f10405,t10405,c10405.box),(f10601,t10601,c10601.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6660 : FifthStrict.CornerKernel.rawCheck f6660 t6660 c6660.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6660 : StrictCut c6660 := physical c6660 f6660 t6660 check6660
theorem check7127 : FifthStrict.CornerKernel.rawCheck f7127 t7127 c7127.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7127 : StrictCut c7127 := physical c7127 f7127 t7127 check7127
theorem check7759 : FifthStrict.CornerKernel.rawCheck f7759 t7759 c7759.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7759 : StrictCut c7759 := physical c7759 f7759 t7759 check7759
theorem check8703 : FifthStrict.CornerKernel.rawCheck f8703 t8703 c8703.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8703 : StrictCut c8703 := physical c8703 f8703 t8703 check8703
theorem check8704 : FifthStrict.CornerKernel.rawCheck f8704 t8704 c8704.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8704 : StrictCut c8704 := physical c8704 f8704 t8704 check8704
theorem check8706 : FifthStrict.CornerKernel.rawCheck f8706 t8706 c8706.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8706 : StrictCut c8706 := physical c8706 f8706 t8706 check8706
theorem check10405 : FifthStrict.CornerKernel.rawCheck f10405 t10405 c10405.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10405 : StrictCut c10405 := physical c10405 f10405 t10405 check10405
theorem check10601 : FifthStrict.CornerKernel.rawCheck f10601 t10601 c10601.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10601 : StrictCut c10601 := physical c10601 f10601 t10601 check10601
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6660
  · exact area7127
  · exact area7759
  · exact area8703
  · exact area8704
  · exact area8706
  · exact area10405
  · exact area10601
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0962
