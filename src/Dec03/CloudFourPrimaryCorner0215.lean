import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0215
def c17711 : Cut := ⟨17711,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-8341792409797002),(-13598483966856393,-12918559768513574),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17711 : AnnotatedLeaf := [⟨⟨5827154292967168,[3, 4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨47834040158525952,[7, 1, 8, 5, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨4473345080881152,[7, 1, 8, 4, 0, 6, 2]⟩,.terminal⟩,⟨⟨13923054505553664,[2, 7, 1, 3, 4, 0, 9, 6]⟩,.terminal⟩]
def t17711 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (0,1) (.branch (1,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done)))
def c22117 : Cut := ⟨22117,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(4759469388399736,5439393586742556),(-9149062643003164,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1614540466412324)]⟩
def f22117 : AnnotatedLeaf := [⟨⟨29333752707609856,[7, 12, 0, 9, 8, 2, 5, 10, 1, 3]⟩,(.cut 2 7 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨28260110697660672,[11, 7, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10153968567917312,[7, 12, 0, 9, 8, 2, 5, 10, 1, 11]⟩,(.cut 2 7 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4309762064740096,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t22117 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (0,3) (.branch (1,3) (.branch (2,3) .done (.branch (1,0) .done .done)) .done) .done)) .done)
def c25889 : Cut := ⟨25889,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f25889 : AnnotatedLeaf := [⟨⟨21701522710582528,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨42054801352441856,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨7188575494645760,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨1112694480257792,[6, 2, 7, 10, 1, 11, 3, 12, 0]⟩,.terminal⟩]
def t25889 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (0,3) (.branch (2,0) (.branch (2,3) .done (.branch (1,3) .done .done)) .done) .done)) .done)
def c25906 : Cut := ⟨25906,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f25906 : AnnotatedLeaf := [⟨⟨21346744214942464,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨44056622483435264,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨1065739974454784,[2, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨5588487365095424,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩]
def t25906 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (2,3) (.branch (1,0) (.branch (0,3) .done .done) .done) .done))) .done)
def c27051 : Cut := ⟨27051,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-10763603109415486,-9687242798473938),(-16318180760227671,-13598483966856393),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f27051 : AnnotatedLeaf := [⟨⟨27419517976775424,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨24541216833121792,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨6849143183360,[6, 2, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨20090010084847360,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t27051 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) (.branch (0,1) (.branch (0,3) .done (.branch (1,0) .done (.branch (2,3) .done .done))) .done) .done))
def c28328 : Cut := ⟨28328,[(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(10611356628042660,14148475504056880),(20397725950284586,21757574346970226),(-6458161865649292,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-5666139379629525),(5439393586742556,8159090380113834),(-2152720621883098,0)]⟩
def f28328 : AnnotatedLeaf := [⟨⟨38674938237747712,[0, 2, 3, 11, 4]⟩,.terminal⟩,⟨⟨13259577362639872,[0, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨17428476309287424,[0, 9, 2, 3, 4]⟩,.terminal⟩,⟨⟨2694602128252928,[0, 9, 2, 3, 5]⟩,.terminal⟩]
def t28328 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (0,0) (.branch (1,1) (.branch (1,3) .done (.branch (0,1) .done .done)) .done) .done) .done))
def c30776 : Cut := ⟨30776,[(9432317002704587,18864634005409174),(155633230544625685,159170349420639905),(0,7074237752028440),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(-1359848396685640,0),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f30776 : AnnotatedLeaf := [⟨⟨23672914083435008,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨11053640378495232,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨19026762298703360,[0, 2, 1, 4, 7]⟩,.terminal⟩,⟨⟨18304277277294336,[6, 7, 0, 8, 3, 1]⟩,.terminal⟩]
def t30776 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) (.branch (1,3) .done (.branch (0,2) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)) .done))
def c33745 : Cut := ⟨33745,[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-7265432098855454),(-2719696793371279,-2039772595028460),(-8879972565267777,-8610882487532389),(-339962099171410,0),(-2152720621883098,-1614540466412324)]⟩
def f33745 : AnnotatedLeaf := [⟨⟨3038898770381056,[2, 7, 1, 11, 4, 12, 0, 9, 6]⟩,.terminal⟩,⟨⟨8224908923421184,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨23606085494120192,[7, 1, 3, 5, 12, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨37187700850005504,[7, 1, 8, 4, 12, 0, 9, 6, 2]⟩,.terminal⟩]
def t33745 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) (.branch (1,1) .done (.branch (1,0) (.branch (1,3) (.branch (0,0) .done .done) .done) .done)) .done))
def cuts : List Cut := [c17711,c22117,c25889,c25906,c27051,c28328,c30776,c33745]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17711,t17711,c17711.box),(f22117,t22117,c22117.box),(f25889,t25889,c25889.box),(f25906,t25906,c25906.box),(f27051,t27051,c27051.box),(f28328,t28328,c28328.box),(f30776,t30776,c30776.box),(f33745,t33745,c33745.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17711 : FifthStrict.CornerKernel.rawCheck f17711 t17711 c17711.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17711 : StrictCut c17711 := physical c17711 f17711 t17711 check17711
theorem check22117 : FifthStrict.CornerKernel.rawCheck f22117 t22117 c22117.box = true := check_of_batch batchCheckOK 1 rfl
theorem area22117 : StrictCut c22117 := physical c22117 f22117 t22117 check22117
theorem check25889 : FifthStrict.CornerKernel.rawCheck f25889 t25889 c25889.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25889 : StrictCut c25889 := physical c25889 f25889 t25889 check25889
theorem check25906 : FifthStrict.CornerKernel.rawCheck f25906 t25906 c25906.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25906 : StrictCut c25906 := physical c25906 f25906 t25906 check25906
theorem check27051 : FifthStrict.CornerKernel.rawCheck f27051 t27051 c27051.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27051 : StrictCut c27051 := physical c27051 f27051 t27051 check27051
theorem check28328 : FifthStrict.CornerKernel.rawCheck f28328 t28328 c28328.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28328 : StrictCut c28328 := physical c28328 f28328 t28328 check28328
theorem check30776 : FifthStrict.CornerKernel.rawCheck f30776 t30776 c30776.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30776 : StrictCut c30776 := physical c30776 f30776 t30776 check30776
theorem check33745 : FifthStrict.CornerKernel.rawCheck f33745 t33745 c33745.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33745 : StrictCut c33745 := physical c33745 f33745 t33745 check33745
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17711
  · exact area22117
  · exact area25889
  · exact area25906
  · exact area27051
  · exact area28328
  · exact area30776
  · exact area33745
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0215
