import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0870
def c20000 : Cut := ⟨20000,[(61310060517579817,62489100142917890),(84890853024341283,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-8610882487532389),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f20000 : AnnotatedLeaf := [⟨⟨18093134887645370,[0, 9, 2, 10, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1899001940266472,[0, 9, 8, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1255288466996877,[0, 9, 2, 3, 11, 7, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨29642545792275815,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21167622950743399,[0, 9, 8, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20000 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done))))
def c20053 : Cut := ⟨20053,[(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,14148475504056880),(-12238635570170754,-10878787173485114),(8072702332061613,8610882487532388),(-12238635570170754,-10878787173485114),(8610882487532388,9149062643003162),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f20053 : AnnotatedLeaf := [⟨⟨3567593537576774,[4, 7, 0, 2, 8, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨597551362755081,[4, 7, 9, 3, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨57224546418062501,[4, 7, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9705859617881295,[4, 7, 9, 8, 3, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨962043101652283,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t20053 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (0,0) .done (.branch (1,0) .done (.branch (1,3) .done .done)))) .done)
def c20067 : Cut := ⟨20067,[(16506554754733027,18864634005409174),(0,28296951008113761),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388)]⟩
def f20067 : AnnotatedLeaf := [⟨⟨915300779627673,[0, 5, 1, 9, 4]⟩,.terminal⟩,⟨⟨2038414291366445,[0, 2, 6, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10375149266868300,[0, 2, 3, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30019794636535054,[2, 3, 12, 1, 4, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨28708935063530461,[0, 2, 12, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t20067 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (0,1) .done (.branch (0,3) .done (.branch (0,0) .done .done)))) .done)
def c20333 : Cut := ⟨20333,[(58951981266903670,60131020892241743),(328952055469322472,339563412097365133),(1768559438007110,3537118876014220),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-9518938776799475,-5439393586742557),(-4305441243766195,-2152720621883098),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f20333 : AnnotatedLeaf := [⟨⟨23027824277587675,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11608782266384248,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5410718771598321,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨142186350398648,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨31868082371959041,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t20333 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (1,2) (.branch (1,3) .done .done) .done))))
def c20429 : Cut := ⟨20429,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-5381801554707744,-4843621399236970),(-4079545190056918,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f20429 : AnnotatedLeaf := [⟨⟨2613641057371969,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13583456283562187,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12411235737659350,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18788341673100039,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24660919286234389,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t20429 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) .done (.branch (2,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done)))
def c20599 : Cut := ⟨20599,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-10225422953944712,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f20599 : AnnotatedLeaf := [⟨⟨2469565143154429,[4, 0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6181490398453882,[2, 10, 1, 5, 4, 9, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21409169776310521,[4, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨34257262977296217,[4, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7740105742712885,[4, 0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t20599 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (2,3) .done (.branch (0,0) .done (.branch (2,0) .done .done)))) .done)
def c20623 : Cut := ⟨20623,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,10611356628042660),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-16318180760227671,-15638256561884852),(-10225422953944712,-9687242798473938),(-5439393586742557,-1359848396685640),(-4305441243766195,-1076360310941549)]⟩
def f20623 : AnnotatedLeaf := [⟨⟨20263725090367068,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20032254481039032,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9748376605370903,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8014431877778933,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13998805983371999,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20623 : CornerProof.Search := (.branch (1,3) .done (.branch (1,0) .done (.branch (0,1) .done (.branch (2,0) .done (.branch (0,0) .done .done)))))
def c20861 : Cut := ⟨20861,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-5381801554707744),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,0)]⟩
def f20861 : AnnotatedLeaf := [⟨⟨5771055446950475,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12015307420924897,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13645444679878998,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨496736517993499,[0, 9, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨40129049972180064,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 7 true (.side 12 true) .terminal .terminal))⟩]
def t20861 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (0,3) .done .done) .done)) .done) .done)
def cuts : List Cut := [c20000,c20053,c20067,c20333,c20429,c20599,c20623,c20861]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20000,t20000,c20000.box),(f20053,t20053,c20053.box),(f20067,t20067,c20067.box),(f20333,t20333,c20333.box),(f20429,t20429,c20429.box),(f20599,t20599,c20599.box),(f20623,t20623,c20623.box),(f20861,t20861,c20861.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20000 : FifthStrict.CornerKernel.rawCheck f20000 t20000 c20000.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20000 : StrictCut c20000 := physical c20000 f20000 t20000 check20000
theorem check20053 : FifthStrict.CornerKernel.rawCheck f20053 t20053 c20053.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20053 : StrictCut c20053 := physical c20053 f20053 t20053 check20053
theorem check20067 : FifthStrict.CornerKernel.rawCheck f20067 t20067 c20067.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20067 : StrictCut c20067 := physical c20067 f20067 t20067 check20067
theorem check20333 : FifthStrict.CornerKernel.rawCheck f20333 t20333 c20333.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20333 : StrictCut c20333 := physical c20333 f20333 t20333 check20333
theorem check20429 : FifthStrict.CornerKernel.rawCheck f20429 t20429 c20429.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20429 : StrictCut c20429 := physical c20429 f20429 t20429 check20429
theorem check20599 : FifthStrict.CornerKernel.rawCheck f20599 t20599 c20599.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20599 : StrictCut c20599 := physical c20599 f20599 t20599 check20599
theorem check20623 : FifthStrict.CornerKernel.rawCheck f20623 t20623 c20623.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20623 : StrictCut c20623 := physical c20623 f20623 t20623 check20623
theorem check20861 : FifthStrict.CornerKernel.rawCheck f20861 t20861 c20861.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20861 : StrictCut c20861 := physical c20861 f20861 t20861 check20861
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20000
  · exact area20053
  · exact area20067
  · exact area20333
  · exact area20429
  · exact area20599
  · exact area20623
  · exact area20861
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0870
