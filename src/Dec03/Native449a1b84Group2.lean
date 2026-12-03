import Dec03.NativePartition
import Dec03.Native449a1b84Group1

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb68_68 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(198078657056796327,212227132560853208),(0,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]
def tgb68_68 : Plan := (.reject (.plain [⟨⟨43640314014102016,[0, 8, 1, 6, 10]⟩,.terminal⟩,⟨⟨28417280023825920,[6, 0, 7, 8, 12, 1]⟩,.terminal⟩]))
theorem okb68_68 : valid tgb68_68 bxb68_68 = true := by decide +kernel
#print axioms okb68_68
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb69_75 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(212227132560853208,226375608064910089),(0,10878787173485113),(-8610882487532389,0),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]
def tgb69_75 : Plan := (.split 8 (.split 6 (.split 5 (.reject (.plain [⟨⟨6613714876057088,[11, 8, 12, 1, 6]⟩,.terminal⟩,⟨⟨34599182097189376,[8, 12, 1, 6, 0]⟩,.terminal⟩,⟨⟨30844697064681472,[11, 8, 1, 6, 0]⟩,.terminal⟩])) (.reject (.plain [⟨⟨72057594037927936,[6, 10, 11, 8, 12, 1]⟩,.terminal⟩]))) (.reject (.plain [⟨⟨34865487828707328,[2, 1, 3, 6, 0]⟩,.terminal⟩,⟨⟨23508233845754112,[11, 2, 12, 1, 5, 6]⟩,.terminal⟩,⟨⟨13683872363466496,[2, 12, 1, 6, 0]⟩,.terminal⟩]))) (.split 2 (.reject (.plain [⟨⟨72057594037927936,[0, 8, 12, 1, 5, 6, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩])) (.split 5 (.reject (.plain [⟨⟨25250116892547072,[1, 6, 10, 0, 7, 8]⟩,.terminal⟩,⟨⟨31730990756446208,[7, 8, 12, 1, 5, 6, 10, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15076486388934656,[5, 6, 10, 0, 8, 12, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩])) (.split 7 (.reject (.plain [⟨⟨72057594037927936,[8, 1, 5, 6, 10, 11]⟩,.terminal⟩])) (.reject (.plain [⟨⟨25538912714529792,[5, 6, 10, 0, 8, 12, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24983406679555328,[10, 0, 7, 8, 12, 1, 5, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21535274643842816,[8, 1, 5, 6, 10, 0]⟩,.terminal⟩]))))))
theorem okb69_75 : valid tgb69_75 bxb69_75 = true := by decide +kernel
#print axioms okb69_75
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb76_82 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(212227132560853208,226375608064910089),(10878787173485113,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]
def tgb76_82 : Plan := (.split 6 (.split 3 (.split 5 (.reject (.corner [⟨⟨41091580379672576,[6, 0, 7, 8, 2, 1]⟩,.terminal⟩,⟨⟨8130266543021568,[7, 8, 1, 6, 0]⟩,.terminal⟩,⟨⟨22835747115233792,[0, 2, 1, 4]⟩,.terminal⟩] (.branch (0,1) .done .done))) (.split 6 (.split 3 (.split 0 (.reject (.corner [⟨⟨20714367764465920,[2, 1, 3, 6, 0]⟩,.terminal⟩,⟨⟨39458067719402496,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨11885158554059520,[8, 1, 3, 6, 0]⟩,.terminal⟩] (.branch (1,3) .done .done))) (.reject (.plain [⟨⟨72057594037927936,[2, 1, 3, 6, 0]⟩,.terminal⟩]))) (.reject (.corner [⟨⟨24505582189922816,[2, 1, 3, 6, 0]⟩,.terminal⟩,⟨⟨12187373297495808,[8, 1, 3, 6, 0]⟩,.terminal⟩,⟨⟨35364638550509312,[0, 2, 1, 4]⟩,.terminal⟩] (.branch (1,3) .done .done)))) (.reject (.plain [⟨⟨24505582189922816,[2, 1, 3, 6, 0]⟩,.terminal⟩,⟨⟨12187373297495808,[8, 1, 3, 6, 0]⟩,.terminal⟩,⟨⟨35364638550509312,[0, 2, 1, 4]⟩,.terminal⟩])))) (.reject (.plain [⟨⟨24505582189922816,[2, 1, 3, 6, 0]⟩,.terminal⟩,⟨⟨12187373297495808,[8, 1, 3, 6, 0]⟩,.terminal⟩,⟨⟨35364638550509312,[0, 2, 1, 4]⟩,.terminal⟩]))) (.reject (.plain [⟨⟨24613674970589696,[2, 1, 3, 6, 0]⟩,.terminal⟩,⟨⟨12241131133508096,[8, 1, 3, 6, 0]⟩,.terminal⟩,⟨⟨35202787933830144,[0, 2, 1, 4]⟩,.terminal⟩])))
theorem okb76_82 : valid tgb76_82 bxb76_82 = true := by decide +kernel
#print axioms okb76_82
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb69_82 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(212227132560853208,226375608064910089),(0,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]
def tgb69_82 : Plan := .split 3 tgb69_75 tgb76_82
theorem okb69_82 : valid tgb69_82 bxb69_82 = true := Bool.and_eq_true_iff.mpr ⟨okb69_75,okb76_82⟩
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb68_82 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(198078657056796327,226375608064910089),(0,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]
def tgb68_82 : Plan := .split 2 tgb68_68 tgb69_82
theorem okb68_82 : valid tgb68_82 bxb68_82 = true := Bool.and_eq_true_iff.mpr ⟨okb68_68,okb69_82⟩
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb67_82 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(198078657056796327,226375608064910089),(0,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-4305441243766195,0),(-21757574346970227,0),(-8610882487532389,0)]
def tgb67_82 : Plan := .split 7 tgb67_67 tgb68_82
theorem okb67_82 : valid tgb67_82 bxb67_82 = true := Bool.and_eq_true_iff.mpr ⟨okb67_67,okb68_82⟩
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb64_82 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(198078657056796327,226375608064910089),(0,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-4305441243766195,0),(-21757574346970227,0),(-17221764975064777,0)]
def tgb64_82 : Plan := .split 8 tgb64_66 tgb67_82
theorem okb64_82 : valid tgb64_82 bxb64_82 = true := Bool.and_eq_true_iff.mpr ⟨okb64_66,okb67_82⟩
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb56_82 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(198078657056796327,226375608064910089),(0,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,0),(-17221764975064777,0)]
def tgb56_82 : Plan := .split 6 tgb56_63 tgb64_82
theorem okb56_82 : valid tgb56_82 bxb56_82 = true := Bool.and_eq_true_iff.mpr ⟨okb56_63,okb64_82⟩
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb55_82 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(169781706048682566,226375608064910089),(0,21757574346970226),(-8610882487532389,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,0),(-17221764975064777,0)]
def tgb55_82 : Plan := .split 2 tgb55_55 tgb56_82
theorem okb55_82 : valid tgb55_82 bxb55_82 = true := Bool.and_eq_true_iff.mpr ⟨okb55_55,okb56_82⟩
end FifthStrict.Native449a1b84

open MoserWorm WormCoverage WormCoverage.Historical FifthStrict
open FifthStrict.NativePartition
set_option maxHeartbeats 0
set_option maxRecDepth 131072
namespace FifthStrict.Native449a1b84
def bxb54_82 : Box := [(56593902016227524,75458536021636699),(205152894808824767,212227132560853208),(169781706048682566,226375608064910089),(0,21757574346970226),(-17221764975064777,0),(-10878787173485114,0),(-8610882487532389,0),(-21757574346970227,0),(-17221764975064777,0)]
def tgb54_82 : Plan := .split 4 tgb54_54 tgb55_82
theorem okb54_82 : valid tgb54_82 bxb54_82 = true := Bool.and_eq_true_iff.mpr ⟨okb54_54,okb55_82⟩
end FifthStrict.Native449a1b84
