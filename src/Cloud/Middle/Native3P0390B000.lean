import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0390B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR00L : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-32636361520455340,-27196967933712784),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 6, 7]⟩,.terminal⟩] .done
def boxR00R : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR00RL : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done
def boxR00RR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-32636361520455340,-27196967933712784),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 7]⟩,.terminal⟩] .done
def boxR01 : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR01L : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-32636361520455340,-27196967933712784),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 6, 7]⟩,.terminal⟩] .done
def boxR01R : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR01RL : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 7]⟩,.terminal⟩] .done
def boxR01RR : Box := [(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 2, 1, 6, 7]⟩,.terminal⟩] .done
def boxR02 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR02L : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-32636361520455340,-27196967933712784),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 8, 2, 1, 6]⟩,.terminal⟩] .done
def boxR02R : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR02RL : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 7]⟩,.terminal⟩] .done
def boxR02RR : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-27196967933712784,-21757574346970227),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 7]⟩,.terminal⟩] .done
def boxR03 : Box := [(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR03L : Box := [(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR03LL : Box := [(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 10, 11]⟩,.terminal⟩] .done
def boxR03LR : Box := [(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR03LRL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR03LRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR03R : Box := [(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 7, 11]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR04L : Box := [(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LL : Box := [(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 10, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR04LR : Box := [(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LRL : Box := [(14148475504056880,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR04LRR : Box := [(14148475504056880,18864634005409174),(127336279536511924,141484755040568805),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 6, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(14148475504056880,18864634005409174),(113187804032455044,141484755040568805),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 7, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(14148475504056880,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR05L : Box := [(14148475504056880,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR05LL : Box := [(14148475504056880,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,212227132560853208),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 10, 11]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR05LR : Box := [(14148475504056880,18864634005409174),(141484755040568805,169781706048682566),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR05LRL : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR05LRR : Box := [(14148475504056880,18864634005409174),(155633230544625685,169781706048682566),(212227132560853208,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 6, 4, 11]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done)
def boxR05R : Box := [(14148475504056880,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 7]⟩,.terminal⟩] .done
def boxR06 : Box := [(14148475504056880,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def boxR06L : Box := [(14148475504056880,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 11]⟩,.terminal⟩] .done
def boxR06R : Box := [(14148475504056880,18864634005409174),(141484755040568805,169781706048682566),(198078657056796327,226375608064910089),(-32636361520455340,-21757574346970227),(-8610882487532389,-4305441243766195),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 6, 10]⟩,.terminal⟩] .done
def boxR07 : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(212227132560853208,226375608064910089),(-19037877553598949,-16318180760227671),(-3229080932824647,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def boxR07L : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(212227132560853208,219301370312881648),(-19037877553598949,-16318180760227671),(-3229080932824647,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done
def boxR07R : Box := [(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-3229080932824647,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def boxR07RL : Box := [(14148475504056880,18864634005409174),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-3229080932824647,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def boxR07RLL : Box := [(14148475504056880,18864634005409174),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-3229080932824647,-2152720621883098),(-21757574346970227,-19037877553598949),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 7]⟩,.terminal⟩] .done
def boxR07RLR : Box := [(14148475504056880,18864634005409174),(141484755040568805,148558992792597245),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-3229080932824647,-2152720621883098),(-19037877553598949,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,1) .done .done)
def boxR07RR : Box := [(14148475504056880,18864634005409174),(148558992792597245,155633230544625685),(219301370312881648,226375608064910089),(-19037877553598949,-16318180760227671),(-3229080932824647,-2152720621883098),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]
def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (2,1) (.branch (2,0) .done .done) .done) .done)) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR00RR,boxR00RR),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RR,boxR01RR),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RR,boxR02RR),(ruleR03LL,boxR03LL),(ruleR03R,boxR03R),(ruleR04LL,boxR04LL),(ruleR04LRR,boxR04LRR),(ruleR04R,boxR04R),(ruleR05LL,boxR05LL),(ruleR05LRR,boxR05LRR),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06R,boxR06R),(ruleR07L,boxR07L),(ruleR07RLL,boxR07RLL),(ruleR07RLR,boxR07RLR),(ruleR07RR,boxR07RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((390,108,0,0),boxR00),((390,108,1,0),boxR01),((390,108,2,0),boxR02),((390,114,0,0),boxR03),((390,114,1,0),boxR04),((390,114,2,0),boxR05),((390,114,3,0),boxR06),((390,299,0,0),boxR07)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((390,114,0,0),boxR03LRL),((390,114,1,0),boxR03LRR),((390,114,2,0),boxR04LRL),((390,114,3,0),boxR05LRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 390 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 390 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 390 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 390 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (390,108,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (390,108,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (390,108,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem exactR03LRL : native3View.lookup (390,114,0,0) = some boxR03LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(390,114,0,0),boxR03LRL,exactR03LRL,hit⟩
theorem exactR03LRR : native3View.lookup (390,114,1,0) = some boxR03LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(390,114,1,0),boxR03LRR,exactR03LRR,hit⟩
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (390,114,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)
theorem exactR04LRL : native3View.lookup (390,114,2,0) = some boxR04LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(390,114,2,0),boxR04LRL,exactR04LRL,hit⟩
theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (390,114,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)
theorem exactR05LRL : native3View.lookup (390,114,3,0) = some boxR05LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(390,114,3,0),boxR05LRL,exactR05LRL,hit⟩
theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (390,114,2,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (390,114,3,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)
theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)
theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 21 rfl
theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)
theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right
theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 22 rfl
theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : hybridView.lookup (390,299,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 7 rfl
end FifthStrict.CloudMiddle.Native3P0390B000
